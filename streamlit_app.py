import os as _os
_os.environ['TABLERO_CARPETA'] = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), 'datos')

# =============================================================================
#  Visor "Obras priorizadas" · Red Vial Nacional — Streamlit
#
#  Intro:   VIDEO_OBRAS.mp4 a pantalla completa; al terminar entra solo.
#  Visor:   mapa MapLibre a pantalla completa. Cada obra se dibuja sobre la red vial (shp)
#           con movimiento: flujo animado sobre el tramo y, en la obra elegida, una animación según su estado:
#           ejecución = tren de 3 máquinas que pavimenta; finalizada = corte de cinta y tránsito;
#           licitación = sobre y firma del contrato; neutralizada = valla y obrero "acá no pasa nada".
#           Filtros por estado y distrito arriba del panel. Una obra puede tener varios tramos (p. ej. en
#           dos rutas): cada uno se traza sobre su ruta y la animación corre en todos.
#           El color de cada obra sale de su ESTADO (finalizada, ejecución, licitación, neutralizada).
#           Panel flotante: lista de obras y, al elegir una, sus datos, el anillo de avance físico
#           y las imágenes de avance con una barra temporal para recorrerlas por fecha.
#
#           Dos pestañas: "Obras Priorizadas" y "Obras por Convenios". Cada una muestra sólo sus obras.
#           En convenios, las filas con el mismo ID_OBRA son una sola obra con varios tramos (o puntos), y la
#           ficha tiene una lupa que abre el PDF si hay enlace.
#
#  Datos:   obras_version_final.gpkg en MyDrive/OBRAS_PRIORIZADAS/VERSION_FINAL (celda 2), que sale de
#           DISTRITOS, OBRAS_LEANDRO, OBRAS_CONVENIOS y documentos.
#           Red vial, provincias y video en MyDrive/TRAMOS_PRIORIZADOS u OBRAS_PRIORIZADAS (como antes).
# =============================================================================
import glob
import hashlib
import json
import os
import re
import shutil
import sqlite3
import tempfile
import unicodedata

import geopandas as gpd
import networkx as nx
import numpy as np
import pandas as pd
import shapely
import streamlit as st
import streamlit.components.v1 as components
from scipy.spatial import cKDTree
from shapely.geometry import GeometryCollection, LineString, MultiLineString, Point
from shapely.ops import linemerge
from pyproj import Geod

st.set_page_config(page_title='Obras priorizadas', page_icon='🚧', layout='wide',
                   initial_sidebar_state='collapsed')

# -----------------------------------------------------------------------------
# 1. Archivos
# -----------------------------------------------------------------------------
# Se busca cada archivo en estas carpetas, en orden (y en sus subcarpetas).
# TABLERO_CARPETA permite apuntar a otra carpeta (p. ej. 'datos/' junto a app_obras.py).
MYDRIVE = '/content/drive/MyDrive'
CARPETAS = [c for c in [os.environ.get('TABLERO_CARPETA'),
                        f'{MYDRIVE}/TRAMOS_PRIORIZADOS',
                        f'{MYDRIVE}/OBRAS_PRIORIZADAS'] if c]
# La base está en VERSION_FINAL y se busca sólo ahí, para no mezclarla con las anteriores.
CARPETAS_BASE = [c for c in [os.environ.get('TABLERO_CARPETA'),
                             f'{MYDRIVE}/OBRAS_PRIORIZADAS/VERSION_FINAL'] if c]


def buscar(nombre, patron=None, carpetas=None):
    """Primer archivo llamado `nombre` (o que cumpla `patron`) en las carpetas, hasta 2 niveles de subcarpetas."""
    for patron_i in [nombre] + ([patron] if patron else []):
        for c in carpetas or CARPETAS:
            if not os.path.isdir(c):
                continue
            for nivel in ('', '*/', '*/*/'):
                hallados = sorted(glob.glob(os.path.join(c, nivel + patron_i)))
                if hallados:
                    return hallados[0]
    return None


PATH_BASE       = buscar('obras_version_final.gpkg', carpetas=CARPETAS_BASE)
PATH_SHP        = buscar('rutasjson_selLine.shp', '*.shp')
PATH_PROVINCIAS = buscar('provincias_ign.geojson')
PATH_VIDEO      = buscar('VIDEO_OBRAS.mp4', '*.mp4')
INTRO_PAUSA_S   = 0.6     # segundos en el último cuadro antes de entrar

# -----------------------------------------------------------------------------
# 2. Parámetros
# -----------------------------------------------------------------------------
SENTIDO = 'A'              # sentido de la red del shp que se usa para trazar
TITULO = 'OBRAS PRIORIZADAS · RED VIAL NACIONAL'
TITULO_CONVENIOS = 'OBRAS POR CONVENIO · RED VIAL NACIONAL'

# Color de cada obra según su ESTADO: (clave que se busca en el texto, leyenda, color principal, tono claro).
# El color principal pinta el vector, el halo, los extremos y el anillo de avance; el tono claro, el flujo animado.
COLORES_ESTADO = [
    ('FINALIZ',   'Finalizada',    '#22c55e', '#bbf7d0'),   # verdes
    ('EJECUC',    'En ejecución',  '#f97316', '#fed7aa'),   # naranjas
    ('LICITAC',   'En licitación', '#38bdf8', '#bae6fd'),   # celestes
    ('NEUTRALIZ', 'Neutralizada',  '#ef4444', '#fecaca'),   # rojos
    # Estados que sólo aparecen en convenios
    ('PENDIENTE', 'Pendiente de inicio',    '#a78bfa', '#ddd6fe'),   # violetas
    ('APROBAC',   'En aprobación proyecto', '#f472b6', '#fbcfe8'),   # rosas
    ('NO ADJUD',  'No adjudicada',          '#a8a29e', '#e7e5e4'),   # grises
]
ESTADOS_PRIORIZADAS = 4      # los primeros de la lista van siempre en la leyenda de obras priorizadas
COLOR_OTRO_ESTADO = ('Otro estado', '#94a3b8', '#e2e8f0')   # gris, para estados que no estén arriba
# Animación de la obra elegida según su estado (ver ESCENA en el visor)
TIPO_ESTADO = {'FINALIZ': 'finalizada', 'EJECUC': 'ejecucion', 'LICITAC': 'licitacion', 'NEUTRALIZ': 'neutralizada'}

MAPA_OSCURO_URL = 'https://tiles.openfreemap.org/styles/dark'
MAPA_CLARO_URL = 'https://tiles.openfreemap.org/styles/positron'
MAPLIBRE_URL = 'https://unpkg.com/maplibre-gl@5/dist/maplibre-gl'
FONDO_INICIAL = 'satelite'          # 'satelite' · 'oscuro' · 'claro'
# Vista al abrir: caja [[oeste, sur], [este, norte]] en grados que tiene que quedar a la vista (de Tucumán a
# Neuquén, con Córdoba al centro). None = encuadrar todas las obras.
VISTA_INICIAL = [[-71.0, -40.0], [-59.8, -26.3]]
# Tramos en RUTA PROVINCIAL: (ID de la obra, ruta). Sólo cambia el texto ("RP" en vez de "RN");
# el dibujo sobre el mapa es el mismo que para cualquier otra ruta (se traza sobre el shp).
RUTAS_PROVINCIALES = {(4383, '307')}

DIST_MAX_SNAP_M = 2000   # aviso si una coordenada queda a más de esto de la ruta
PUENTE_HUECOS_M = 300    # une cortes de la red de hasta esta distancia
ID_CONVENIO_BASE = 10_000_000   # se suma al ID de los convenios para que no choque con un ID SIGO


# -----------------------------------------------------------------------------
# Utilidades
# -----------------------------------------------------------------------------
def reparar(txt):
    """Arregla tildes mal leídas ('CÃ³rdoba' -> 'Córdoba')."""
    if not isinstance(txt, str):
        return txt
    if 'Ã' in txt or 'Â' in txt:
        for cod in ('cp1252', 'latin-1'):
            try:
                return txt.encode(cod).decode('utf-8')
            except (UnicodeEncodeError, UnicodeDecodeError):
                pass
    return txt


def sin_tildes(txt):
    txt = unicodedata.normalize('NFKD', str(txt))
    return ''.join(c for c in txt if not unicodedata.combining(c))


def norm_texto(txt):
    if txt is None or (isinstance(txt, float) and np.isnan(txt)):
        return ''
    return re.sub(r'\s+', ' ', re.sub(r'[^a-z0-9 ]', ' ', sin_tildes(reparar(txt)).lower())).strip()


def norm_ruta(val):
    """9, 9.0, '0009', 'RN 9' -> '9'   |  '40A' -> '40A'  |  'A005', 'A-05', 'A5' -> 'A5'."""
    if val is None or (isinstance(val, float) and np.isnan(val)):
        return ''
    if isinstance(val, (int, float, np.integer, np.floating)) and float(val).is_integer():
        return str(int(val))
    s = re.sub(r'[^A-Z0-9]', '', sin_tildes(val).upper())
    s = re.sub(r'^(RN|RUTA|R)(?=\d)', '', s)
    return re.sub(r'^([A-Z])0+(?=\d)', r'\1', s.lstrip('0')) or '0'


def buscar_columna(df, nombre):
    objetivo = norm_texto(nombre)
    for c in df.columns:
        if norm_texto(c) == objetivo:
            return c
    raise KeyError(f"No encontré la columna '{nombre}'. Columnas: {list(df.columns)}")


def vacio(v):
    return v is None or v == '' or (isinstance(v, float) and np.isnan(v))


def txt(v):
    return '' if vacio(v) else str(reparar(v))


def solo_lineas(g):
    if g is None or g.is_empty:
        return None
    if g.geom_type == 'LineString':
        return g
    if g.geom_type == 'MultiLineString':
        m = linemerge(g)
        return m if not m.is_empty else None
    partes = [p for p in getattr(g, 'geoms', []) if p.geom_type in ('LineString', 'MultiLineString')]
    return solo_lineas(shapely.union_all(partes)) if partes else None


def drive_id(url):
    url = str(url or '')
    m = re.search(r'/d/([\w-]{20,})', url) or re.search(r'[?&]id=([\w-]{20,})', url)
    return m[1] if m and 'google.com' in url else None


def youtube_id(url):
    m = re.search(r'(?:youtu\.be/|youtube\.com/(?:watch\?v=|embed/|shorts/))([\w-]{11})', str(url or ''))
    return m[1] if m else None


def doc_urls(enlace, did, fecha):
    """Imagen o video de avance. Drive da miniatura para los dos (en un video, un cuadro) y el visor
    /preview reproduce cualquiera, así que no hace falta saber de qué tipo es cada archivo."""
    did = did or drive_id(enlace)
    if did:
        base = f'https://drive.google.com/thumbnail?id={did}&sz='
        return dict(fecha=fecha, thumb=base + 'w640', full=base + 'w2000',
                    embed=f'https://drive.google.com/file/d/{did}/preview', link=enlace)
    yt = youtube_id(enlace)
    if yt:
        return dict(fecha=fecha, thumb=f'https://img.youtube.com/vi/{yt}/hqdefault.jpg', full='',
                    embed=f'https://www.youtube.com/embed/{yt}?autoplay=1', link=enlace)
    return dict(fecha=fecha, thumb=enlace, full=enlace, embed='', link=enlace)


def color_estado(estado):
    """(leyenda, color principal, tono claro, tipo de animación) según el texto del ESTADO."""
    e = sin_tildes(txt(estado)).upper()
    for clave, leyenda, color, claro in COLORES_ESTADO:
        if clave in e:
            return leyenda, color, claro, TIPO_ESTADO.get(clave, 'otro')
    return COLOR_OTRO_ESTADO + ('otro',)


# -----------------------------------------------------------------------------
# Red como grafo: el tramo es el camino más corto entre los dos puntos
# -----------------------------------------------------------------------------
def construir_grafo(lineas_m):
    G = nx.Graph()
    for geom in lineas_m.explode(index_parts=False).geometry:
        if geom is None or geom.is_empty:
            continue
        xy = [tuple(np.round(c[:2], 2)) for c in geom.coords]
        for a, b in zip(xy[:-1], xy[1:]):
            if a != b:
                G.add_edge(a, b, weight=float(np.hypot(b[0] - a[0], b[1] - a[1])))
    comp = {n: i for i, cc in enumerate(nx.connected_components(G)) for n in cc}
    if len(set(comp.values())) > 1:      # puentes entre piezas que no llegan a tocarse
        nodos = list(G.nodes)
        arbol = cKDTree(nodos)
        for n in [n for n in nodos if G.degree(n) == 1]:
            for j in arbol.query_ball_point(n, PUENTE_HUECOS_M):
                m = nodos[j]
                if comp[m] != comp[n]:
                    G.add_edge(n, m, weight=float(np.hypot(m[0] - n[0], m[1] - n[1])), puente=True)
    aristas = [LineString([u, v]) for u, v in G.edges]
    return G, aristas, shapely.STRtree(aristas)


def anclar(G, aristas, arbol, punto, etiqueta):
    i = arbol.nearest(punto)
    seg = aristas[i]
    d = seg.distance(punto)
    q = seg.interpolate(seg.project(punto))
    nodo = (etiqueta, round(q.x, 2), round(q.y, 2))
    u, v = seg.coords[0], seg.coords[-1]
    G.add_edge(nodo, u, weight=q.distance(Point(u)))
    G.add_edge(nodo, v, weight=q.distance(Point(v)))
    return nodo, (q.x, q.y), d, i


def tramo_por_red(G, aristas, arbol, p_ini, p_fin):
    """Ancla los dos puntos, busca el camino y deja el grafo como estaba."""
    n1 = n2 = None
    try:
        n1, q1, d1, e1 = anclar(G, aristas, arbol, p_ini, 'ini')
        n2, q2, d2, e2 = anclar(G, aristas, arbol, p_fin, 'fin')
        if e1 == e2:
            G.add_edge(n1, n2, weight=float(np.hypot(q2[0] - q1[0], q2[1] - q1[1])))
        try:
            camino = nx.shortest_path(G, n1, n2, weight='weight')
        except nx.NetworkXNoPath:
            return None, d1, d2
        xy = [(n[1], n[2]) if isinstance(n[0], str) else n for n in camino]
        return LineString(xy), d1, d2
    finally:
        G.remove_nodes_from([n for n in (n1, n2) if n is not None and n in G])


# -----------------------------------------------------------------------------
# 3. Procesamiento (se cachea: sólo se recalcula si cambian los archivos)
# -----------------------------------------------------------------------------
def firma_archivos(*paths):
    return tuple((p, os.path.getmtime(p) if p and os.path.exists(p) else None) for p in paths)


def leer_vector(path, log):
    """gpd.read_file tolerante a tildes en Latin-1 (Windows): pasa con shp cuyo .cpg dice UTF-8 sin serlo
    y con GeoJSON guardados en Latin-1. En ese caso los lee igual y lo anota en el log."""
    try:
        return gpd.read_file(path)
    except UnicodeDecodeError:
        pass
    nombre = os.path.basename(path)
    if path.lower().endswith(('.geojson', '.json')):
        tmp = os.path.join(tempfile.gettempdir(), 'utf8_' + hashlib.md5(path.encode()).hexdigest()[:8] + '.geojson')
        with open(path, 'rb') as f:
            crudo = f.read()
        with open(tmp, 'wb') as f:
            f.write(crudo.decode('cp1252', errors='replace').encode('utf-8'))
        g = gpd.read_file(tmp)
    else:                                        # shp: el .dbf está en Latin-1
        g = gpd.read_file(path, encoding='cp1252')
    log.append(f'⚠ {nombre} tiene las tildes en Latin-1 (Windows), no en UTF-8: se leyó igual.')
    return g


def texto_sqlite(b):
    """Texto de SQLite: UTF-8 y, si no lo es, Latin-1 (no corta la lectura por una tilde)."""
    try:
        return b.decode('utf-8')
    except UnicodeDecodeError:
        return b.decode('cp1252', errors='replace')


def leer_sqlite(path, consultas):
    """Lee desde una copia local (SQLite sobre Google Drive puede fallar o bloquearse)."""
    tmp = os.path.join(tempfile.gettempdir(), 'visor_' + hashlib.md5(path.encode()).hexdigest()[:8] + '.gpkg')
    shutil.copyfile(path, tmp)
    with sqlite3.connect(f'file:{tmp}?mode=ro', uri=True) as con:
        con.text_factory = texto_sqlite
        return {k: pd.read_sql_query(q, con) for k, q in consultas.items()}


@st.cache_data(show_spinner='Trazando las obras sobre la red vial…')
def procesar(path_shp, path_base, path_prov, firma):
    log = []
    try:
        B = leer_sqlite(path_base, {
            # DISTRITO: el nombre sale de la tabla DISTRITOS (columna Nombre) por la clave del distrito
            'obra': 'SELECT o.*, d.nombre AS distrito_nombre FROM obra o '
                    'LEFT JOIN distrito d ON d.id_distrito = o.id_distrito ORDER BY o.id_obra',
            'doc': 'SELECT * FROM documento ORDER BY id_obra, fecha IS NULL, fecha, id_documento',
            'meta': 'SELECT clave, valor FROM metadatos',
        })
    except Exception as e:  # noqa: BLE001
        if 'no such table' in str(e) or 'no such column' in str(e):
            raise ValueError(f'{path_base} es de una versión anterior. Volvé a ejecutar la celda 2 '
                             '(Base de datos).') from e
        raise
    try:        # cada obra tiene uno o más tramos (varias filas con el mismo ID en OBRAS_LEANDRO)
        T = leer_sqlite(path_base, {'t': 'SELECT * FROM tramo ORDER BY id_obra, orden'})['t']
    except Exception:  # noqa: BLE001  (base anterior, sin tabla tramo: un tramo por obra)
        T = B['obra'][['id_obra', 'ruta', 'tramo', 'seccion', 'km', 'lat_ini', 'lon_ini', 'lat_fin', 'lon_fin']].copy()
        T['orden'] = 1
    try:        # obras de convenios (tabla convenio de la base de prueba)
        C = leer_sqlite(path_base, {'c': 'SELECT c.*, d.nombre AS distrito_nombre FROM convenio c '
                                         'LEFT JOIN distrito d ON d.id_distrito = c.id_distrito '
                                         'ORDER BY c.id_convenio, c.orden'})['c']
    except Exception as e:  # noqa: BLE001
        log.append(f'⚠ No se pudieron leer los convenios: {e}')
        C = pd.DataFrame()
    meta = dict(zip(B['meta']['clave'], B['meta']['valor']))
    log.append(f"Base generada {meta.get('generado', '?')}: {meta.get('errores', '?')} errores y "
               f"{meta.get('avisos', '?')} avisos en el control de calidad")

    # ---- Provincias (contornos) ----
    prov = None
    if path_prov and os.path.exists(path_prov):
        prov = leer_vector(path_prov, log).to_crs(4326)
        prov = prov.rename(columns={buscar_columna(prov, 'nombre'): 'nombre'})[['nombre', 'geometry']]
        prov['nombre'] = prov['nombre'].map(reparar)
        prov['geometry'] = prov.geometry.simplify(0.003, preserve_topology=True)
    else:
        log.append('⚠ No encontré provincias_ign.geojson: no se dibujan contornos.')

    # ---- SHP: sentido A ----
    red = None
    if path_shp and os.path.exists(path_shp):
        red = leer_vector(path_shp, log)
        if red.crs is None:
            log.append('⚠ El shp no trae .prj: asumo WGS84 (EPSG:4326)')
            red = red.set_crs(4326)
        red = red.to_crs(4326)
        c_ruta = buscar_columna(red, 'cod_ruta')
        try:
            c_sent = buscar_columna(red, 'sentido')
            red = red[red[c_sent].astype(str).str.strip().str.upper() == SENTIDO]
        except KeyError:
            log.append('⚠ El shp no tiene columna "sentido": se usa toda la red.')
        red = red[red.geometry.notna() & ~red.geometry.is_empty].copy()
        red['_ruta'] = red[c_ruta].map(norm_ruta)
    else:
        log.append('⚠ No encontré el shp de la red vial: las obras se dibujan en línea recta.')

    cache = {}

    def red_de(ruta):
        if red is None:
            return None
        if ruta not in cache:
            sub = red[red['_ruta'] == ruta]
            if sub.empty:
                cache[ruta] = None
            else:
                crs_m = sub.estimate_utm_crs()
                sub_m = sub.to_crs(crs_m)
                cache[ruta] = dict(crs=crs_m, sub=sub_m, grafo=construir_grafo(sub_m))
        return cache[ruta]

    def trazar(f, etiqueta):
        recta = LineString([(f['lon_ini'], f['lat_ini']), (f['lon_fin'], f['lat_fin'])])
        info = red_de(f['_ruta'])
        if info is None:
            if red is not None:
                log.append(f'⚠ {etiqueta}: la ruta no está en el shp; se dibuja en línea recta.')
            return recta, 'recta'
        pts = gpd.GeoSeries([Point(f['lon_ini'], f['lat_ini']), Point(f['lon_fin'], f['lat_fin'])],
                            crs=4326).to_crs(info['crs'])
        p1, p2 = pts.iloc[0], pts.iloc[1]
        if p1.distance(p2) < 1:      # inicio = fin: ruta completa
            geom = solo_lineas(shapely.union_all(info['sub'].geometry.values))
            d1 = d2 = geom.distance(p1) if geom is not None else 0
        else:
            geom, d1, d2 = tramo_por_red(*info['grafo'], p1, p2)
        if geom is None:
            log.append(f'⚠ {etiqueta}: no se pudo trazar sobre la red; se dibuja en línea recta.')
            return recta, 'recta'
        if max(d1, d2) > DIST_MAX_SNAP_M:
            log.append(f'⚠ {etiqueta}: coordenada a {max(d1, d2) / 1000:.1f} km de la ruta.')
        return gpd.GeoSeries([geom], crs=info['crs']).to_crs(4326).iloc[0].simplify(0.0002), 'red'

    # ---- Imágenes / videos de avance por obra (ya vienen ordenados por fecha) ----
    docs = {}
    for _, r in B['doc'].iterrows():
        docs.setdefault(int(r['id_obra']), []).append(
            doc_urls(txt(r['enlace']), txt(r.get('drive_id')), txt(r.get('fecha'))[:10] or None))

    # ---- Obras (cada una con sus tramos; cada tramo se traza sobre su propia ruta) ----
    def camino(g):
        """Coordenadas de un tramo como una sola línea continua (para el tren y el tránsito)."""
        partes = [g] if g.geom_type == 'LineString' else list(getattr(g, 'geoms', []))
        coords = []
        for p in partes:
            c = [list(map(lambda v: round(v, 6), xy[:2])) for xy in p.coords]
            if coords and c and np.hypot(c[0][0] - coords[-1][0], c[0][1] - coords[-1][1]) > \
                    np.hypot(c[-1][0] - coords[-1][0], c[-1][1] - coords[-1][1]):
                c = c[::-1]           # encadenar las piezas por su extremo más cercano
            coords += c
        return coords

    tramos_de = {int(i): g for i, g in T.groupby('id_obra')}
    filas, caminos, tramos_info, rutas_obras = [], {}, {}, set()
    for _, f in B['obra'].iterrows():
        i = int(f['id_obra'])
        g = tramos_de.get(i, T.iloc[0:0])
        lineas, info = [], []
        for _, tr in g.iterrows():
            ruta = norm_ruta(tr['ruta'])
            provincial = (i, ruta) in RUTAS_PROVINCIALES
            sigla = 'RP' if provincial else 'RN'
            etq = f'Obra {i} · {sigla} {ruta}' + (f' (tramo {int(tr["orden"])} de {len(g)})' if len(g) > 1 else '')
            if any(vacio(tr[c]) for c in ('lat_ini', 'lon_ini', 'lat_fin', 'lon_fin')):
                log.append(f'✗ {etq}: faltan coordenadas; no se dibuja.')
                continue
            geom, origen = trazar({**tr.to_dict(), '_ruta': ruta}, etq)
            rutas_obras.add(ruta)
            geom = solo_lineas(geom) or geom
            lineas += [geom] if geom.geom_type == 'LineString' else list(getattr(geom, 'geoms', []))
            info.append({'ruta': ruta, 'ruta_txt': txt(tr['ruta']), 'sigla': sigla, 'tramo': txt(tr['tramo']),
                         'seccion': txt(tr['seccion']), 'km': None if vacio(tr['km']) else float(tr['km']),
                         'trazado': origen, 'coords': camino(geom)})
        if not info:
            if len(g) == 0:
                log.append(f'✗ Obra {i}: no tiene tramos; no se dibuja.')
            continue
        estado_ley, color, claro, tipo = color_estado(f['estado'])
        lista_docs = docs.get(i, [])
        caminos[i] = [t.pop('coords') for t in info]
        tramos_info[i] = info
        filas.append({
            'id': i,                                            # ID SIGO (OBRAS_LEANDRO.ID)
            'grupo': 'priorizadas', 'id_vis': i, 'convenio': '', 'tipo_obra': '', 'tipo_convenio': '', 'doc_embed': '', 'doc_link': '',
            'obra': txt(f['obra']),
            'ruta': ' / '.join(dict.fromkeys(t['ruta'] for t in info)),
            'ruta_txt': ' / '.join(dict.fromkeys(t['ruta_txt'] or t['ruta'] for t in info)),
            # 'RN 38 / 79', 'RP 307', 'RN 38 / RP 307'
            'ruta_etq': ' / '.join(sig + ' ' + ' / '.join(dict.fromkeys(t['ruta_txt'] or t['ruta'] for t in info if t['sigla'] == sig))
                                   for sig in dict.fromkeys(t['sigla'] for t in info)),
            'n_tramos': len(info),
            'distrito': txt(f['distrito_nombre']),
            'tramo': txt(f['tramo']), 'seccion': txt(f['seccion']),
            'km': None if vacio(f['km']) else float(f['km']),
            'estado': txt(f['estado']), 'estado_ley': estado_ley, 'tipo': tipo, 'color': color, 'color_claro': claro,
            'avance': None if vacio(f['avance_fisico']) else float(f['avance_fisico']),
            'fecha_fin': txt(f['fecha_finalizacion'])[:10], 'fecha_fin_txt': txt(f['fecha_finalizacion_texto']),
            'n_docs': len(lista_docs),
            'ultima': next((d['fecha'] for d in reversed(lista_docs) if d['fecha']), ''),
            'trazado': 'recta' if any(t['trazado'] == 'recta' for t in info) else 'red',
            'geometry': lineas[0] if len(lineas) == 1 else MultiLineString(lineas),
        })
    n_prior = len(filas)

    # ---- Obras por convenio: las filas con el mismo ID son una obra con varios tramos o puntos ----
    geod = Geod(ellps='WGS84')
    for n, g in (C.groupby('id_convenio') if len(C) else []):
        n = int(n)
        i = ID_CONVENIO_BASE + n
        f = g.iloc[0]
        geoms, info, cams = [], [], []
        for _, tr in g.iterrows():
            ruta, ruta_txt = norm_ruta(tr['ruta']), txt(tr['ruta'])
            etq = f'Convenio {n} · RN {ruta_txt}'
            t = {'ruta': ruta, 'ruta_txt': ruta_txt, 'sigla': 'RN', 'tramo': txt(tr['tramo']), 'seccion': '',
                 'km': None, 'puntual': bool(tr['puntual']), 'trazado': 'red',
                 'prog_ini': None if vacio(tr['prog_ini']) else float(tr['prog_ini']),
                 'prog_fin': None if vacio(tr['prog_fin']) else float(tr['prog_fin'])}
            if t['puntual']:                               # sin coordenada final: un punto
                geoms.append(Point(tr['lon_ini'], tr['lat_ini']))
                cams.append([[round(tr['lon_ini'], 6), round(tr['lat_ini'], 6)]])
            else:
                geom, t['trazado'] = trazar({**tr.to_dict(), '_ruta': ruta}, etq)
                geom = solo_lineas(geom) or geom
                if t['prog_ini'] is not None and t['prog_fin'] is not None:      # control, queda en ver_log()
                    medida, entre = geod.geometry_length(geom) / 1000, abs(t['prog_fin'] - t['prog_ini'])
                    if abs(medida - entre) > entre * 0.2 + 2:
                        log.append(f'⚠ {etq}: el trazado mide {medida:.1f} km y entre progresivas hay {entre:.1f} km.')
                geoms += [geom] if geom.geom_type == 'LineString' else list(geom.geoms)
                cams.append(camino(geom))
            rutas_obras.add(ruta)
            info.append(t)
        estado_ley, color, claro, tipo = color_estado(f['estado'])
        enlace = next((txt(e) for e in g['enlace'] if txt(e)), '')
        did = drive_id(enlace)
        etq_rutas = 'RN ' + ' / '.join(dict.fromkeys(t['ruta_txt'] for t in info))
        # Título: el tipo de obra o, si es genérico ("Obra", "TFO"), el tramo
        obra, tramo = txt(f['obra']), txt(f['tramo'])
        titulo = obra
        if norm_texto(obra) in ('', 'obra', 'tfo'):
            titulo = tramo if norm_texto(tramo) not in ('', 'sin datos') else f'{obra or "Obra"} · {etq_rutas}'
        caminos[i], tramos_info[i] = cams, info
        if all(x.geom_type == 'Point' for x in geoms):
            geometria = geoms[0] if len(geoms) == 1 else GeometryCollection(geoms)     # MultiPoint se dibujaría unido por una línea
        elif any(x.geom_type == 'Point' for x in geoms):
            geometria = GeometryCollection(geoms)
        else:
            geometria = geoms[0] if len(geoms) == 1 else MultiLineString(geoms)
        filas.append({
            'id': i, 'grupo': 'convenios', 'id_vis': n, 'convenio': txt(f['ultimo_convenio']),
            'tipo_obra': obra, 'tipo_convenio': txt(f['tipo_convenio']),
            'doc_embed': f'https://drive.google.com/file/d/{did}/preview' if did else enlace, 'doc_link': enlace,
            'obra': titulo, 'ruta': info[0]['ruta'], 'ruta_txt': info[0]['ruta_txt'], 'ruta_etq': etq_rutas, 'n_tramos': len(info),
            'distrito': ' / '.join(dict.fromkeys(txt(d) for d in g['distrito_nombre'] if txt(d))),
            'tramo': tramo, 'seccion': '', 'km': None,
            'estado': txt(f['estado']).upper(), 'estado_ley': estado_ley, 'tipo': tipo, 'color': color, 'color_claro': claro,
            'avance': None, 'fecha_fin': '', 'fecha_fin_txt': '', 'n_docs': 0, 'ultima': '',
            'trazado': 'recta' if any(t['trazado'] == 'recta' for t in info) else 'red', 'geometry': geometria,
        })
    log.append(f'Convenios: dibujadas {len(filas) - n_prior} obras ({len(C)} tramos o puntos)')
    O = gpd.GeoDataFrame(filas, geometry='geometry', crs=4326)
    if O.empty:
        raise ValueError('Ninguna obra tiene coordenadas para dibujar.')
    log.append(f'Priorizadas: dibujadas {n_prior} de {len(B["obra"])} obras · '
               f'{sum(map(len, docs.values()))} imágenes/videos')

    # Leyenda: cada pestaña muestra los suyos (ver leyenda() en el visor); "otro", sólo si aparece
    estados = [[ley, c] for _, ley, c, _ in COLORES_ESTADO]
    if (O['estado_ley'] == COLOR_OTRO_ESTADO[0]).any():
        estados.append(list(COLOR_OTRO_ESTADO[:2]))

    # Red de contexto: sólo las rutas de las obras
    contexto = None
    if red is not None:
        contexto = red[red['_ruta'].isin(rutas_obras)][['_ruta', 'geometry']].rename(columns={'_ruta': 'ruta'})
        contexto['geometry'] = contexto.geometry.simplify(0.0005)
        faltan = sorted(rutas_obras - set(red['_ruta']))
        if faltan:
            log.append(f'⚠ Rutas de obras que no están en el shp: {faltan}')

    for linea in log:      # queda en el log de Streamlit (ver_log() en Colab)
        print('[visor]', linea, flush=True)
    return dict(O=O, caminos=caminos, tramos=tramos_info, docs=docs, red=contexto, prov=prov,
                estados=estados, meta=meta, log=log)


# -----------------------------------------------------------------------------
# 4. Visor: un solo componente HTML (mapa, animación, panel y galería)
# -----------------------------------------------------------------------------
PLANTILLA = r"""<!doctype html>
<html lang="es"><head><meta charset="utf-8">
<link href="__MAPLIBRE__.css" rel="stylesheet">
<script src="__MAPLIBRE__.js"></script>
<style>
  :root { --panel: rgba(10,16,28,.78); --borde: rgba(255,255,255,.16); --texto:#e8edf6; --tenue:#9aa8bf;
          --ancho-panel: 400px; }
  * { box-sizing: border-box; }
  html, body { margin:0; height:100%; background:#05080d; color:var(--texto);
               font:14px/1.4 system-ui,-apple-system,'Segoe UI',Roboto,sans-serif; overflow:hidden; }
  #map { position:absolute; inset:0; }
  .vidrio { background:var(--panel); border:1px solid var(--borde); border-radius:14px;
            backdrop-filter:blur(12px); -webkit-backdrop-filter:blur(12px); box-shadow:0 12px 40px rgba(0,0,0,.45); }

  /* Título y leyenda */
  .cab { position:absolute; top:14px; left:14px; z-index:3; padding:10px 16px; max-width:calc(100% - var(--ancho-panel) - 60px); }
  .cab h1 { margin:0; font-size:17px; letter-spacing:.06em; font-weight:700; }
  .cab .sub { color:var(--tenue); font-size:12.5px; margin-top:2px; }
  .leyenda { display:flex; flex-wrap:wrap; gap:4px 14px; margin-top:7px; font-size:12px; }
  .leyenda span { display:flex; align-items:center; gap:6px; }
  .leyenda i { width:20px; height:5px; border-radius:3px; display:inline-block; }

  /* Controles abajo a la izquierda */
  .ctrl { position:absolute; left:14px; bottom:30px; z-index:3; display:flex; gap:6px; padding:6px; }
  .ctrl button { background:transparent; color:var(--texto); border:1px solid transparent; border-radius:9px;
                 padding:6px 11px; font:600 12.5px system-ui,sans-serif; cursor:pointer; }
  .ctrl button:hover { background:rgba(255,255,255,.08); }
  .ctrl button.on { background:rgba(255,255,255,.16); border-color:rgba(255,255,255,.25); }
  #b-anim:not(.on) { opacity:.55; text-decoration:line-through; }
  .ctrl .sep { width:1px; background:var(--borde); margin:2px 3px; }

  /* Panel derecho */
  .panel { position:absolute; top:14px; right:14px; bottom:14px; width:var(--ancho-panel); z-index:3;
           display:flex; flex-direction:column; transition:transform .35s ease, opacity .35s ease; }
  body.sin-panel .panel { transform:translateX(calc(100% + 20px)); opacity:0; pointer-events:none; }
  .panel-cab { display:flex; align-items:center; gap:8px; padding:12px 14px 10px; border-bottom:1px solid var(--borde); }
  .panel-cab b { flex:1; font-size:15px; }
  .panel-cuerpo { flex:1; overflow-y:auto; padding:12px 14px 16px; }
  .panel-cuerpo::-webkit-scrollbar { width:8px; } .panel-cuerpo::-webkit-scrollbar-thumb { background:rgba(255,255,255,.18); border-radius:4px; }
  /* Pestañas Priorizadas / Convenios */
  .pest { flex:1; padding:7px 6px; border-radius:9px; border:1px solid var(--borde); background:rgba(255,255,255,.05);
          color:var(--tenue); font:700 13px system-ui,sans-serif; white-space:nowrap; cursor:pointer; transition:background .15s, color .15s; }
  .pest:hover { background:rgba(255,255,255,.11); color:var(--texto); }
  .pest.on { background:rgba(255,255,255,.2); border-color:rgba(255,255,255,.34); color:#fff; }
  .pest:focus-visible, .lupa-doc:focus-visible { outline:2px solid #fff; outline-offset:2px; }
  .panel-sub { display:none; align-items:center; gap:8px; padding:8px 14px; border-bottom:1px solid var(--borde); }
  body.en-detalle .panel-sub { display:flex; } body.en-detalle .filtros { display:none; }
  /* Número de convenio con la lupa que abre el PDF */
  .conv { display:flex; align-items:center; gap:8px; }
  .conv span { min-width:0; overflow-wrap:anywhere; }
  .lupa-doc { flex:none; width:28px; height:28px; padding:0; display:inline-flex; align-items:center; justify-content:center;
              border-radius:8px; border:1px solid var(--borde); background:rgba(255,255,255,.12); color:var(--texto); cursor:pointer; }
  .lupa-doc:hover { background:rgba(255,255,255,.26); }
  .lupa-doc svg { width:15px; height:15px; pointer-events:none; }
  .lb iframe.pdf { width:min(94vw, 1000px); height:84vh; aspect-ratio:auto; background:#fff; }
  .lb-pie a { color:#9cc8ff; margin-left:8px; }
  .btn { background:rgba(255,255,255,.08); color:var(--texto); border:1px solid var(--borde); border-radius:8px;
         padding:5px 10px; font:600 12.5px system-ui,sans-serif; cursor:pointer; text-decoration:none; display:inline-flex; align-items:center; gap:5px; }
  .btn:hover { background:rgba(255,255,255,.16); }
  .abrir-panel { position:absolute; top:14px; right:14px; z-index:3; display:none; }
  body.sin-panel .abrir-panel { display:inline-flex; }

  /* Tarjetas de obra */
  .resumen { color:var(--tenue); font-size:12.5px; margin:0 0 10px; }
  .tarjeta { display:flex; gap:10px; padding:9px; border-radius:11px; cursor:pointer; margin-bottom:8px;
             border:1px solid var(--borde); background:rgba(255,255,255,.04); transition:background .15s, transform .15s; }
  .tarjeta:hover { background:rgba(255,255,255,.10); transform:translateX(-2px); }
  .tarjeta .mini { width:86px; height:64px; border-radius:8px; flex:none; background:#1b2433 center/cover no-repeat;
                   border-left:4px solid var(--c); display:flex; align-items:center; justify-content:center; font-size:22px; }
  .tarjeta .t { font-weight:650; line-height:1.25; display:-webkit-box; -webkit-box-orient:vertical; -webkit-line-clamp:3; overflow:hidden; }
  .m.una { white-space:nowrap; overflow:hidden; text-overflow:ellipsis; }
  .claves.fila { flex-direction:row; justify-content:space-between; }
  .tarjeta .m { color:var(--tenue); font-size:12px; margin-top:3px; }
  .mini-barra { height:3px; border-radius:2px; background:rgba(255,255,255,.12); margin-top:6px; overflow:hidden; }
  .mini-barra i { display:block; height:100%; border-radius:2px; }
  .btn:disabled { opacity:.35; cursor:default; }
  .chip { display:inline-block; padding:1px 8px; border-radius:20px; font-size:11.5px; font-weight:700;
          background:rgba(255,255,255,.12); margin:0 4px 4px 0; }

  /* Detalle */
  .det-titulo { font-size:17px; font-weight:700; line-height:1.25; margin:2px 0 8px; }
  table.datos { border-collapse:collapse; width:100%; font-size:12.8px; margin:6px 0 4px; }
  table.datos td { padding:4px 0; border-bottom:1px solid rgba(255,255,255,.08); vertical-align:top; }
  table.datos td:first-child { color:var(--tenue); width:112px; font-size:11.5px; letter-spacing:.04em; text-transform:uppercase; padding-top:6px; }
  .punto { display:inline-block; width:9px; height:9px; border-radius:50%; margin-right:6px; vertical-align:0; }

  /* Avance físico (anillo de segmentos) + finalización y longitud */
  .resumen-obra { display:flex; align-items:center; gap:14px; margin:10px 0 6px; padding:10px 12px;
                  border:1px solid var(--borde); border-radius:12px; background:rgba(255,255,255,.04); }
  .anillo { flex:none; width:118px; text-align:center; }
  .anillo .rot { font-size:11px; letter-spacing:.05em; text-transform:uppercase; color:var(--tenue); margin-bottom:2px; }
  .anillo svg { width:118px; height:118px; display:block; }
  .anillo .seg { transition:fill .25s ease; }
  .anillo .pct { font:700 21px system-ui,sans-serif; fill:var(--texto); }
  .claves { flex:1; display:flex; flex-direction:column; gap:10px; min-width:0; }
  .claves .k { color:var(--tenue); font-size:11px; letter-spacing:.05em; text-transform:uppercase; }
  .claves .v { font-size:17px; font-weight:700; line-height:1.2; }

  /* Imágenes de avance con barra temporal */
  .tl-tit { display:flex; align-items:baseline; justify-content:space-between; margin:16px 0 8px; }
  .tl-tit b { font-size:13.5px; } .tl-tit span { color:var(--tenue); font-size:12px; }
  .escena { position:relative; aspect-ratio:16/10; border-radius:11px; overflow:hidden; background:#1b2433;
            border:1px solid var(--borde); }
  .capa { position:absolute; inset:0; display:grid; gap:4px; opacity:0; pointer-events:none; transition:opacity .45s ease; }
  .capa.on { opacity:1; pointer-events:auto; }
  .capa.n2 { grid-template-columns:1fr 1fr; } .capa.n3, .capa.n4 { grid-template-columns:1fr 1fr; grid-auto-rows:1fr; }
  .capa.n3 .cel:first-child { grid-column:1 / -1; }
  .capa.muchas { grid-template-columns:repeat(3, 1fr); grid-auto-rows:1fr; }
  .cel { position:relative; overflow:hidden; cursor:zoom-in; background:#1b2433; min-height:0; }
  .cel img { width:100%; height:100%; object-fit:cover; display:block; transition:transform .3s; }
  .cel:hover img { transform:scale(1.05); }
  .cel .lupa { position:absolute; right:7px; bottom:7px; padding:2px 7px; border-radius:7px; font-size:12px;
               background:rgba(0,0,0,.55); border:1px solid rgba(255,255,255,.3); opacity:0; transition:opacity .2s; }
  .cel:hover .lupa { opacity:1; }
  .sello { position:absolute; left:8px; top:8px; z-index:2; padding:3px 9px; border-radius:8px; font:700 12.5px system-ui,sans-serif;
           background:rgba(5,8,13,.72); border:1px solid rgba(255,255,255,.22); pointer-events:none; }
  .tl { margin-top:10px; }
  .tl-fila { display:flex; align-items:center; gap:6px; }
  .tl-fila .btn { padding:4px 9px; flex:none; }
  .tl-pista { position:relative; flex:1; height:42px; margin:0 4px; }
  .tl-pista input { position:absolute; left:0; right:0; top:4px; width:100%; margin:0; -webkit-appearance:none; appearance:none;
                    background:transparent; height:18px; cursor:pointer; z-index:2; }
  .tl-pista input::-webkit-slider-runnable-track { height:4px; border-radius:2px; background:transparent; }
  .tl-pista input::-moz-range-track { height:4px; background:transparent; }
  .tl-pista input::-webkit-slider-thumb { -webkit-appearance:none; width:16px; height:16px; margin-top:-6px; border-radius:50%;
                    background:#fff; border:3px solid var(--c); box-shadow:0 0 0 4px rgba(255,255,255,.12); }
  .tl-pista input::-moz-range-thumb { width:12px; height:12px; border-radius:50%; background:#fff; border:3px solid var(--c); }
  .tl-riel { position:absolute; left:8px; right:8px; top:11px; height:4px; border-radius:2px; background:rgba(255,255,255,.15); }
  .tl-hecho { position:absolute; left:0; top:0; bottom:0; border-radius:2px; background:var(--c); transition:width .3s ease; }
  .tl-marca { position:absolute; top:-3px; width:2px; height:10px; margin-left:-1px; background:rgba(255,255,255,.45); }
  .tl-etq { position:absolute; top:13px; transform:translateX(-50%); font-size:10.5px; color:var(--tenue); white-space:nowrap; cursor:pointer; }
  .tl-etq.on { color:var(--texto); font-weight:700; }
  .tl-etq.borde-i { transform:none; } .tl-etq.borde-d { transform:translateX(-100%); }
  .falla { position:absolute; inset:0; display:flex; flex-direction:column; align-items:center; justify-content:center;
           text-align:center; padding:8px; font-size:11.5px; color:var(--tenue); gap:4px; }
  .falla a { color:#9cc8ff; }
  .vacio { color:var(--tenue); padding:10px 0; }

  /* Visor de fotos y videos */
  .lb { position:fixed; inset:0; z-index:20; background:rgba(2,4,8,.92); display:none; align-items:center; justify-content:center; }
  .lb.on { display:flex; }
  .lb-medio { max-width:88vw; max-height:80vh; display:flex; align-items:center; justify-content:center; }
  .lb img { max-width:88vw; max-height:80vh; border-radius:8px; box-shadow:0 10px 50px rgba(0,0,0,.6); }
  .lb iframe { width:min(88vw, calc(80vh * 16 / 9)); aspect-ratio:16/9; border:0; border-radius:8px; background:#000; }
  .lb-x { position:absolute; top:16px; right:20px; font-size:28px; }
  .lb-flecha { position:absolute; top:50%; transform:translateY(-50%); font-size:30px; padding:10px 16px; }
  .lb-ant { left:18px; } .lb-sig { right:18px; }
  .lb-pie { position:absolute; bottom:18px; left:50%; transform:translateX(-50%); padding:5px 14px; border-radius:20px;
            background:rgba(5,8,13,.6); color:var(--texto); font-size:13px; text-align:center; white-space:nowrap; }

  .tip { position:absolute; z-index:4; pointer-events:none; display:none; padding:6px 10px; font-size:12.5px;
         background:rgba(10,16,28,.92); border:1px solid var(--borde); border-radius:8px; max-width:320px; }
  .aviso { position:absolute; inset:0; display:flex; align-items:center; justify-content:center; color:var(--tenue); }

  /* Máquinas del tren de obra */
  .maq { width:calc(64px * var(--k, 1)); height:calc(36px * var(--k, 1)); pointer-events:none; }
  .maq > div { width:100%; height:100%; transition:opacity .4s; filter:drop-shadow(0 2px 3px rgba(0,0,0,.7)); }
  .maq svg { width:100%; height:100%; overflow:visible; }
  .rueda { transform-box:fill-box; transform-origin:center; animation:giro .9s linear infinite; }
  .baliza { animation:baliza 0.9s steps(2, jump-none) infinite; }
  @keyframes giro { to { transform:rotate(360deg); } }
  @keyframes baliza { 0% { opacity:1; } 100% { opacity:.15; } }
  /* Escenas animadas por estado */
  .escena-m, .veh { pointer-events:none; }
  .escena-m > div, .veh > div { width:100%; height:100%; transition:opacity .35s; filter:drop-shadow(0 3px 4px rgba(0,0,0,.6)); }
  .escena-m svg, .veh svg { width:100%; height:100%; display:block; overflow:visible; }
  .e-icono { width:calc(56px * var(--k, 1)); height:calc(56px * var(--k, 1)); }
  .e-cinta { width:calc(120px * var(--k, 1)); height:calc(80px * var(--k, 1)); }
  .e-sobre { width:calc(120px * var(--k, 1)); height:calc(100px * var(--k, 1)); }
  .e-valla { width:calc(124px * var(--k, 1)); height:calc(100px * var(--k, 1)); }
  .v-auto { width:calc(40px * var(--k, 1)); height:calc(18.2px * var(--k, 1)); }
  .v-camion { width:calc(58px * var(--k, 1)); height:calc(23.6px * var(--k, 1)); }
  .escena-m svg *, .icono svg * { transform-box:view-box; }

  /* Finalizada: corte de cinta (una sola vez) */
  .cinta .tijera { animation:tij-entra 2.6s ease forwards; }
  .cinta .hoja-a { transform-origin:60px 24px; animation:hoja-a 2.6s ease forwards; }
  .cinta .hoja-b { transform-origin:60px 24px; animation:hoja-b 2.6s ease forwards; }
  .cinta .c-izq { transform-origin:20px 35.8px; animation:c-izq 2.6s ease-in forwards; }
  .cinta .c-der { transform-origin:100px 35.8px; animation:c-der 2.6s ease-in forwards; }
  .cinta .destellos { transform-origin:60px 34px; opacity:0; animation:destellos 2.6s ease forwards; }
  @keyframes tij-entra { 0% { transform:translateY(-28px); opacity:0; } 22% { transform:translateY(0); opacity:1; }
                         62% { transform:translateY(0); opacity:1; } 100% { transform:translateY(-22px); opacity:0; } }
  @keyframes hoja-a { 0%, 28% { transform:rotate(-20deg); } 44%, 100% { transform:rotate(0); } }
  @keyframes hoja-b { 0%, 28% { transform:rotate(20deg); } 44%, 100% { transform:rotate(0); } }
  @keyframes c-izq { 0%, 44% { transform:rotate(0); } 74% { transform:rotate(64deg); } 86% { transform:rotate(55deg); } 100% { transform:rotate(60deg); } }
  @keyframes c-der { 0%, 44% { transform:rotate(0); } 74% { transform:rotate(-64deg); } 86% { transform:rotate(-55deg); } 100% { transform:rotate(-60deg); } }
  @keyframes destellos { 0%, 44% { opacity:0; transform:scale(.3); } 58% { opacity:1; transform:scale(1.12); } 100% { opacity:0; transform:scale(1); } }

  /* Licitación: sobre, contrato y firma (bucle de 7 s) */
  .sobre * { animation-duration:7s; animation-iteration-count:infinite; animation-timing-function:ease-in-out; }
  .sobre .s-todo { animation-name:s-todo; }
  .sobre .s-solapa-ce { transform-origin:60px 50px; animation-name:s-ce; }
  .sobre .s-solapa-ab { transform-origin:60px 50px; animation-name:s-ab; }
  .sobre .s-doc { animation-name:s-doc; }
  .sobre .s-firma { stroke-dasharray:1; stroke-dashoffset:1; animation-name:s-firma; animation-timing-function:linear; }
  .sobre .s-lapicera { opacity:0; animation-name:s-lap; animation-timing-function:linear; }
  .sobre .s-ok { transform-origin:100px 24px; opacity:0; animation-name:s-ok; }
  @keyframes s-todo { 0% { opacity:0; } 4%, 91% { opacity:1; } 97%, 100% { opacity:0; } }
  @keyframes s-ce { 0%, 13% { transform:scaleY(1); } 21%, 97% { transform:scaleY(0); } 100% { transform:scaleY(1); } }
  @keyframes s-ab { 0%, 19% { transform:scaleY(0); } 27%, 97% { transform:scaleY(1); } 100% { transform:scaleY(0); } }
  @keyframes s-doc { 0%, 27% { transform:translateY(0); } 41%, 97% { transform:translateY(-36px); } 100% { transform:translateY(0); } }
  @keyframes s-firma { 0%, 48% { stroke-dashoffset:1; } 76%, 97% { stroke-dashoffset:0; } 100% { stroke-dashoffset:1; } }
  @keyframes s-lap { 0%, 42% { opacity:0; transform:translate(78px, 26px); } 47% { opacity:1; transform:translate(54px, 50px); }
                     52% { transform:translate(57px, 44px); } 56% { transform:translate(60px, 50px); } 61% { transform:translate(64px, 44px); }
                     65% { transform:translate(68px, 50px); } 70% { transform:translate(72px, 49px); } 73% { transform:translate(75px, 47px); }
                     76% { opacity:1; transform:translate(82px, 46px); } 82% { opacity:0; transform:translate(94px, 32px); } 100% { opacity:0; transform:translate(94px, 32px); } }
  @keyframes s-ok { 0%, 77% { opacity:0; transform:scale(0); } 83% { opacity:1; transform:scale(1.18); } 87%, 97% { opacity:1; transform:scale(1); } 100% { opacity:0; transform:scale(0); } }

  /* Neutralizada: obrero que mira a los costados y se encoge de hombros (bucle de 6 s) */
  .valla .o-arriba, .valla .o-cabeza, .valla .o-ojos, .valla .o-cejas, .valla [class^="o-brazo"], .valla [class^="o-ante"],
  .valla .o-globo, .valla .o-preg, .valla .o-punt { animation-duration:6s; animation-iteration-count:infinite; animation-timing-function:ease-in-out; }
  .valla .o-arriba { animation-name:o-arriba; }
  .valla .o-cabeza { animation-name:o-cabeza; }
  .valla .o-ojos { animation-name:o-ojos; }
  .valla .o-cejas { animation-name:o-cejas; }
  .valla .o-brazo-i { transform-origin:87.5px 52px; animation-name:o-brazo-i; }
  .valla .o-ante-i { transform-origin:83.5px 62px; animation-name:o-ante-i; }
  .valla .o-brazo-d { transform-origin:104.5px 52px; animation-name:o-brazo-d; }
  .valla .o-ante-d { transform-origin:108.5px 62px; animation-name:o-ante-d; }
  .valla .o-globo { opacity:0; animation-name:o-globo; }
  .valla .o-preg { animation-name:o-preg; }
  .valla .o-punt { animation-name:o-punt; }
  @keyframes o-cabeza { 0%, 4% { transform:translate(0, 0); } 10%, 19% { transform:translate(-1.8px, 0); } 26%, 35% { transform:translate(1.8px, 0); }
                        41% { transform:translate(0, 0); } 49%, 72% { transform:translate(0, 1.8px); } 80%, 100% { transform:translate(0, 0); } }
  @keyframes o-ojos { 0%, 4% { transform:translateX(0); } 10%, 19% { transform:translateX(-1.4px); } 26%, 35% { transform:translateX(1.4px); } 41%, 100% { transform:translateX(0); } }
  @keyframes o-cejas { 0%, 42% { transform:translateY(0); } 49%, 72% { transform:translateY(-1.3px); } 80%, 100% { transform:translateY(0); } }
  @keyframes o-arriba { 0%, 42% { transform:translateY(0); } 49%, 72% { transform:translateY(-2.6px); } 80%, 100% { transform:translateY(0); } }
  @keyframes o-brazo-i { 0%, 42% { transform:rotate(0); } 50%, 72% { transform:rotate(30deg); } 80%, 100% { transform:rotate(0); } }
  @keyframes o-ante-i { 0%, 42% { transform:rotate(0); } 50%, 72% { transform:rotate(80deg); } 80%, 100% { transform:rotate(0); } }
  @keyframes o-brazo-d { 0%, 42% { transform:rotate(0); } 50%, 72% { transform:rotate(-30deg); } 80%, 100% { transform:rotate(0); } }
  @keyframes o-ante-d { 0%, 42% { transform:rotate(0); } 50%, 72% { transform:rotate(-80deg); } 80%, 100% { transform:rotate(0); } }
  @keyframes o-globo { 0%, 7% { opacity:0; } 11%, 36% { opacity:1; } 41%, 46% { opacity:0; } 51%, 74% { opacity:1; } 80%, 100% { opacity:0; } }
  @keyframes o-preg { 0%, 40% { opacity:1; } 41%, 100% { opacity:0; } }
  @keyframes o-punt { 0%, 45% { opacity:0; } 46%, 100% { opacity:1; } }

  /* Filtros (arriba del panel) */
  .filtros { display:flex; gap:6px; align-items:center; padding:8px 14px; border-bottom:1px solid var(--borde); }
  .filtros select { flex:1; min-width:0; height:28px; padding:0 24px 0 9px; border-radius:8px; cursor:pointer;
                    background:rgba(255,255,255,.07) url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 10 6'%3E%3Cpath d='M1 1l4 4 4-4' stroke='%239aa8bf' stroke-width='1.6' fill='none' stroke-linecap='round'/%3E%3C/svg%3E") no-repeat right 8px center / 10px 6px;
                    color:var(--texto); border:1px solid var(--borde); font:600 12px system-ui,sans-serif;
                    -webkit-appearance:none; appearance:none; text-overflow:ellipsis; }
  .filtros select:hover { background-color:rgba(255,255,255,.13); }
  .filtros select.activo { border-color:#9cc8ff; background-color:rgba(156,200,255,.14); }
  .filtros option { background:#111827; color:#e8edf6; }
  .filtros .btn { height:28px; padding:0 8px; flex:none; }
  /* Ícono del estado cuando la obra no tiene imágenes */
  .tarjeta .mini svg { width:50px; height:50px; }
  .tramos { display:flex; flex-direction:column; gap:6px; }
  .tramo-it { padding:8px 10px; border-radius:10px; border:1px solid var(--borde); border-left:4px solid var(--c);
              background:rgba(255,255,255,.04); cursor:pointer; transition:background .15s; }
  .tramo-it:hover, .tramo-it.on { background:rgba(255,255,255,.11); }
  .tramo-cab { display:flex; align-items:center; justify-content:space-between; }
  .tramo-cab .chip { margin:0; } .tramo-km { font-weight:700; font-size:12.5px; }
  .tramo-t { font-size:12.8px; margin-top:4px; } .tramo-s { color:var(--tenue); font-size:12px; margin-top:1px; }
  .sin-img { display:flex; align-items:center; gap:12px; margin-top:6px; padding:10px 12px; border-radius:11px;
             border:1px dashed var(--borde); background:rgba(255,255,255,.03); color:var(--tenue); font-size:12.5px; }
  .sin-img svg { width:64px; height:64px; flex:none; }
  .maplibregl-ctrl-group { background:rgba(10,16,28,.8) !important; }
  /* zoom, escala y créditos a la izquierda del panel (si no, quedan tapados) */
  .maplibregl-ctrl-bottom-right { right:calc(var(--ancho-panel) + 26px); transition:right .35s ease; }
  body.sin-panel .maplibregl-ctrl-bottom-right { right:0; }
  .maplibregl-ctrl-group button span { filter:invert(1); }
</style></head>
<body>
<div id="map"></div>

<div class="cab vidrio">
  <h1 id="titulo"></h1>
  <div class="sub" id="sub"></div>
  <div class="leyenda" id="leyenda"></div>
</div>

<div class="ctrl vidrio">
  <button data-fondo="satelite">Satélite</button>
  <button data-fondo="oscuro">Oscuro</button>
  <button data-fondo="claro">Claro</button>
  <span class="sep"></span>
  <button id="b-anim" class="on" title="Mostrar u ocultar la animación de la obra elegida (según su estado)">🎬 Animación</button>
  <button id="b-todo" title="Ver todas las obras">⤢ Todas</button>
</div>

<button class="btn abrir-panel vidrio" id="b-abrir">☰ Obras</button>
<div class="panel vidrio">
  <div class="panel-cab">
    <button class="pest" data-pest="priorizadas">Obras Priorizadas</button>
    <button class="pest" data-pest="convenios">Obras por Convenio</button>
    <button class="btn" id="b-cerrar" title="Ocultar el panel">✕</button></div>
  <div class="panel-sub"><span id="volver"></span><b id="panel-tit"></b></div>
  <div class="filtros">
    <select id="f-estado" title="Filtrar por estado"></select>
    <select id="f-distrito" title="Filtrar por distrito"></select>
    <button class="btn" id="f-limpiar" title="Quitar filtros" style="display:none">✕</button>
  </div>
  <div class="panel-cuerpo" id="cuerpo"></div>
</div>

<div class="lb" id="lb">
  <button class="btn lb-x" id="lb-x">✕</button>
  <button class="btn lb-flecha lb-ant" id="lb-ant">‹</button>
  <div class="lb-medio" id="lb-medio"></div>
  <button class="btn lb-flecha lb-sig" id="lb-sig">›</button>
  <div class="lb-pie" id="lb-pie"></div>
</div>
<div class="tip" id="tip"></div>

<script>
const D = __DATOS__;
const $ = id => document.getElementById(id);
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const num = (v, d = 1) => v == null ? '–' : (+v).toLocaleString('es-AR', { maximumFractionDigits: d });
function msg(type, extra) { window.parent.postMessage(Object.assign({ isStreamlitMessage: true, type }, extra || {}), '*'); }
msg('streamlit:componentReady', { apiVersion: 1 });
msg('streamlit:setFrameHeight', { height: 900 });

const OBRAS = D.obras.features;
const PORID = Object.fromEntries(OBRAS.map(f => [f.properties.id, f.properties]));
let PEST = 'priorizadas';      // pestaña activa: 'priorizadas' o 'convenios'
const delGrupo = g => OBRAS.filter(f => f.properties.grupo === g);
let sel = null, fondo = D.fondoInicial, animar = true;   // animar: la escena de la obra elegida (según su estado)

// ---------------------------------------------------------------- fondos
const GLIFOS = 'https://tiles.openfreemap.org/fonts/{fontstack}/{range}.pbf';
const ESTILOS = {
  satelite: { version: 8, glyphs: GLIFOS,
    sources: {
      sat: { type: 'raster', tileSize: 256, maxzoom: 19,
             tiles: ['https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}'],
             attribution: 'Imágenes © Esri, Maxar, Earthstar Geographics' },
      ref: { type: 'raster', tileSize: 256, maxzoom: 19,
             tiles: ['https://server.arcgisonline.com/ArcGIS/rest/services/Reference/World_Boundaries_and_Places/MapServer/tile/{z}/{y}/{x}'] } },
    layers: [{ id: 'fondo', type: 'background', paint: { 'background-color': '#0b0f14' } },
             { id: 'sat', type: 'raster', source: 'sat', paint: { 'raster-brightness-max': 0.8, 'raster-saturation': -0.15 } },
             { id: 'ref', type: 'raster', source: 'ref', paint: { 'raster-opacity': 0.75 } }] },
  oscuro: D.mapaOscuroUrl,
  claro: D.mapaClaroUrl,
};

// ---------------------------------------------------------------- recorridos (km acumulados)
const R = 6371.0088, rad = Math.PI / 180;
function dist(a, b) {
  const dLa = (b[1] - a[1]) * rad, dLo = (b[0] - a[0]) * rad;
  const h = Math.sin(dLa / 2) ** 2 + Math.cos(a[1] * rad) * Math.cos(b[1] * rad) * Math.sin(dLo / 2) ** 2;
  return 2 * R * Math.asin(Math.sqrt(h));
}
// CAM[id]: los tramos de la obra (uno o más), cada uno con sus coordenadas y km acumulados
const CAM = {};
for (const [id, lista] of Object.entries(D.caminos)) {
  CAM[id] = lista.map(c => {
    const cum = [0];
    for (let i = 1; i < c.length; i++) cum.push(cum[i - 1] + dist(c[i - 1], c[i]));
    return { c, cum, len: cum[cum.length - 1] || 0 };
  });
}
const largoObra = id => (CAM[id] || []).reduce((s, k) => s + k.len, 0);
function indice(k, d) {               // último vértice con km <= d
  let lo = 0, hi = k.cum.length - 1;
  while (lo < hi - 1) { const m = (lo + hi) >> 1; if (k.cum[m] <= d) lo = m; else hi = m; }
  return lo;
}
function puntoEn(k, d) {
  d = Math.max(0, Math.min(k.len, d));
  const i = indice(k, d), a = k.c[i], b = k.c[Math.min(i + 1, k.c.length - 1)];
  const s = k.cum[i + 1] > k.cum[i] ? (d - k.cum[i]) / (k.cum[i + 1] - k.cum[i]) : 0;
  return [a[0] + (b[0] - a[0]) * s, a[1] + (b[1] - a[1]) * s];
}
function hasta(k, d) {                // el recorrido desde el inicio hasta el km d
  if (d <= 0) return [];
  const i = indice(k, d);
  return k.c.slice(0, i + 1).concat([puntoEn(k, d)]);
}
// ---------------------------------------------------------------- máquinas (dibujos propios, de perfil y mirando a la derecha)
const AM = '#f5b400', AM2 = '#e08a00', OSC = '#1d2430', VID = '#a8dcff', LIN = '#0b0d10';
const SVG = {
  fresadora: `<svg viewBox="0 0 64 36">
    <path d="M42 17 L61 3.5 L63.5 6.5 L46 21z" fill="${OSC}" stroke="${LIN}" stroke-width=".8"/>
    <path d="M47 16 L59 7.5" stroke="#4b5563" stroke-width="1" stroke-dasharray="1.5 1.5"/>
    <path d="M4 13.5 h42 v10.5 H4z" fill="${AM}" stroke="${LIN}" stroke-width="1"/>
    <rect x="17" y="23.5" width="17" height="4.5" fill="#4b5563" stroke="${LIN}" stroke-width=".8"/>
    <path d="M12 13.5 V5 h17 v8.5z" fill="${AM}" stroke="${LIN}" stroke-width="1"/>
    <rect x="15" y="7" width="11" height="5.5" rx="1" fill="${VID}" stroke="${LIN}" stroke-width=".7"/>
    <rect x="10" y="3" width="21" height="2.6" rx="1" fill="${OSC}"/>
    <rect class="baliza" x="19" y="0.6" width="3" height="2.4" rx="1" fill="#ff9f1a"/>
    <rect x="2" y="25" width="13" height="8" rx="4" fill="${OSC}"/>
    <rect x="35" y="25" width="13" height="8" rx="4" fill="${OSC}"/>
    <g class="rueda"><circle cx="8.5" cy="29" r="2.6" fill="#6b7280"/><path d="M8.5 26.4v5.2" stroke="${LIN}" stroke-width=".8"/></g>
    <g class="rueda"><circle cx="41.5" cy="29" r="2.6" fill="#6b7280"/><path d="M41.5 26.4v5.2" stroke="${LIN}" stroke-width=".8"/></g>
  </svg>`,
  terminadora: `<svg viewBox="0 0 64 36">
    <rect x="1" y="23" width="13" height="6" rx="1" fill="#4b5563" stroke="${LIN}" stroke-width=".8"/>
    <path d="M9 14 h36 v12 H9z" fill="${AM}" stroke="${LIN}" stroke-width="1"/>
    <path d="M43 12 L61 7 V21 L46 26z" fill="${AM2}" stroke="${LIN}" stroke-width="1"/>
    <path d="M45.5 12.4 L59.5 8.6 V11.5 L45.5 15.2z" fill="#111"/>
    <rect x="11" y="2" width="24" height="2.8" rx="1" fill="${OSC}"/>
    <path d="M13 4.8 V14 M33 4.8 V14" stroke="${LIN}" stroke-width="1.6"/>
    <rect x="19" y="8.5" width="8" height="5.5" rx="1" fill="${OSC}"/>
    <circle cx="23" cy="7" r="2" fill="#ff7a1a"/>
    <rect class="baliza" x="21.5" y="-0.4" width="3" height="2.4" rx="1" fill="#ff9f1a"/>
    <rect x="11" y="25" width="34" height="8.5" rx="4.2" fill="${OSC}"/>
    <g class="rueda"><circle cx="16" cy="29.2" r="2.6" fill="#6b7280"/><path d="M16 26.6v5.2" stroke="${LIN}" stroke-width=".8"/></g>
    <g class="rueda"><circle cx="28" cy="29.2" r="2.6" fill="#6b7280"/><path d="M28 26.6v5.2" stroke="${LIN}" stroke-width=".8"/></g>
    <g class="rueda"><circle cx="40" cy="29.2" r="2.6" fill="#6b7280"/><path d="M40 26.6v5.2" stroke="${LIN}" stroke-width=".8"/></g>
  </svg>`,
  rodillo: `<svg viewBox="0 0 64 36">
    <path d="M5 16 h36 l5 -3 h5 v11 H5z" fill="${AM}" stroke="${LIN}" stroke-width="1"/>
    <path d="M15 16 V5.5 h17 l2 10.5z" fill="${AM}" stroke="${LIN}" stroke-width="1"/>
    <rect x="18" y="7.5" width="12" height="7" rx="1" fill="${VID}" stroke="${LIN}" stroke-width=".7"/>
    <rect x="13" y="3.2" width="22" height="2.6" rx="1" fill="${OSC}"/>
    <rect class="baliza" x="22.5" y="0.8" width="3" height="2.4" rx="1" fill="#ff9f1a"/>
    <path d="M41 13 h13 v6 h-13z" fill="${OSC}"/>
    <g class="rueda"><circle cx="14" cy="26" r="8" fill="${OSC}"/><circle cx="14" cy="26" r="3.4" fill="${AM}"/>
      <path d="M14 18.5 v15 M6.5 26 h15" stroke="#4b5563" stroke-width="1"/></g>
    <g class="rueda"><circle cx="50" cy="24.5" r="10" fill="#4b5563" stroke="${LIN}" stroke-width="1"/>
      <circle cx="50" cy="24.5" r="4" fill="${AM}"/><path d="M50 14.5 v20 M40 24.5 h20" stroke="#6b7280" stroke-width="1"/></g>
  </svg>`,
};
const TREN = ['fresadora', 'terminadora', 'rodillo'];   // de adelante hacia atrás
const SEPARACION_PX = 68;     // distancia entre máquinas en pantalla (cada máquina mide 64 px)
const CICLO_S = 28;           // segundos que tarda el tren en recorrer una obra
const PAUSA_S = 2.5;          // pausa al llegar al final, antes de volver a empezar

// ---------------------------------------------------------------- íconos por estado (obras sin imágenes)
const ICONO = {
  ejecucion: `<svg viewBox="0 0 64 64">
    <ellipse cx="32" cy="59.5" rx="25" ry="2.6" fill="#000" opacity=".3"/>
    <circle cx="32" cy="9.5" r="6.5" fill="#ff4d6d" opacity=".25"/>
    <path d="M28.6 12.2 a3.4 3.4 0 0 1 6.8 0 z" fill="#ff3b5c"/><circle cx="31" cy="9.8" r=".9" fill="#fff" opacity=".7"/>
    <rect x="27.5" y="12" width="9" height="2.2" rx="1.1" fill="#6e6390"/>
    <rect x="14" y="14" width="36" height="5.5" rx="2.75" fill="#ffc21a"/><rect x="16" y="14.6" width="32" height="1.6" rx=".8" fill="#ffe082"/>
    <rect x="17" y="19.5" width="30" height="12.5" fill="#3b3350"/>
    <rect x="19.6" y="21.4" width="11" height="9.6" rx="1.6" fill="#5d5480"/><rect x="33.4" y="21.4" width="11" height="9.6" rx="1.6" fill="#5d5480"/>
    <path d="M20.6 30 L27 22.4 H29.4 L23 30 Z M34.4 30 L40.8 22.4 H42.4 L36 30 Z" fill="#fff" opacity=".18"/>
    <rect x="9.6" y="20.5" width="4.2" height="7" rx="1.6" fill="#5d5480"/><rect x="50.2" y="20.5" width="4.2" height="7" rx="1.6" fill="#5d5480"/>
    <path d="M13.8 23 H17 M47 23 H50.2" stroke="#3b3350" stroke-width="1.4"/>
    <path d="M12 32 H52 L55.5 47.5 H8.5 Z" fill="#f5b400"/><path d="M12 32 H52 L52.8 35.4 H11.2 Z" fill="#ffd54a"/>
    <path d="M20 35.5 H44 L38.4 46.5 H25.6 Z" fill="#4a3f63"/><path d="M21.6 36.5 H42.4 L41.4 38.4 H22.6 Z" fill="#6e6390"/>
    <rect x="4.6" y="38" width="9.4" height="12" rx="2.4" fill="#f5b400"/><rect x="50" y="38" width="9.4" height="12" rx="2.4" fill="#f5b400"/>
    <rect x="5.6" y="39" width="7.4" height="2" rx="1" fill="#ffd54a"/><rect x="51" y="39" width="7.4" height="2" rx="1" fill="#ffd54a"/>
    <g clip-path="url(#cl-paragolpe)"><rect x="7" y="47.5" width="50" height="9" fill="#f5b400"/>
      <path d="M5 56.5 L11 47.5 H16 L10 56.5Z M17 56.5 L23 47.5 H28 L22 56.5Z M29 56.5 L35 47.5 H40 L34 56.5Z M41 56.5 L47 47.5 H52 L46 56.5Z M53 56.5 L59 47.5 H64 L58 56.5Z" fill="#2f2a3d"/></g>
    <rect x="8" y="56" width="14" height="3" rx="1.5" fill="#2f2a3d"/><rect x="42" y="56" width="14" height="3" rx="1.5" fill="#2f2a3d"/>
  </svg>`,
  finalizada: `<svg viewBox="0 0 64 64">
    <ellipse cx="32" cy="59.5" rx="27" ry="2.4" fill="#000" opacity=".3"/>
    <rect x="7.5" y="21" width="6.5" height="35" rx="2.2" fill="#a99cc8"/><rect x="50" y="21" width="6.5" height="35" rx="2.2" fill="#a99cc8"/>
    <rect x="8.6" y="22" width="1.8" height="33" rx=".9" fill="#fff" opacity=".35"/><rect x="51.1" y="22" width="1.8" height="33" rx=".9" fill="#fff" opacity=".35"/>
    <rect x="4.8" y="54.6" width="12" height="4" rx="2" fill="#7d71a6"/><rect x="47.2" y="54.6" width="12" height="4" rx="2" fill="#7d71a6"/>
    <circle cx="10.75" cy="17.4" r="5.2" fill="#e8436f"/><circle cx="53.25" cy="17.4" r="5.2" fill="#e8436f"/>
    <circle cx="9.2" cy="15.8" r="1.6" fill="#fff" opacity=".55"/><circle cx="51.7" cy="15.8" r="1.6" fill="#fff" opacity=".55"/>
    <path d="M14 25.5 Q21 27.5 27.5 33.5 L25.6 36.6 Q19.6 31 14 29.6 Z" fill="#e8436f"/>
    <path d="M50 25.5 Q43 27.5 36.5 33.5 L38.4 36.6 Q44.4 31 50 29.6 Z" fill="#e8436f"/>
    <path d="M14 25.5 Q21 27.5 27.5 33.5 L26.9 34.4 Q20.6 28.8 14 27 Z" fill="#ff7a9c"/>
    <path d="M27 47 L39.6 17.4 Q40.4 16.2 41.4 17 L33.2 41.6 Z" fill="#f5c518"/><path d="M37 47 L24.4 17.4 Q23.6 16.2 22.6 17 L30.8 41.6 Z" fill="#e0a800"/>
    <circle cx="25.6" cy="49.6" r="4.2" fill="none" stroke="#f5c518" stroke-width="2.6"/><circle cx="38.4" cy="49.6" r="4.2" fill="none" stroke="#e0a800" stroke-width="2.6"/>
    <circle cx="32" cy="41.8" r="1.5" fill="#8a6d00"/>
    <path d="M20 6 l1.2 3.4 3.4 1.2 -3.4 1.2 -1.2 3.4 -1.2 -3.4 -3.4 -1.2 3.4 -1.2z" fill="#ffd54a"/>
    <path d="M45 40 l.9 2.5 2.5 .9 -2.5 .9 -.9 2.5 -.9 -2.5 -2.5 -.9 2.5 -.9z" fill="#ffd54a"/>
  </svg>`,
  licitacion: `<svg viewBox="0 0 64 64">
    <ellipse cx="32" cy="59.5" rx="27" ry="2.4" fill="#000" opacity=".3"/>
    <path d="M14 30 L6 23.5 Q5.4 22.4 6.6 22 L17.5 21 L24 30 Z" fill="#e0823a"/>
    <path d="M50 30 L58 23.5 Q58.6 22.4 57.4 22 L46.5 21 L40 30 Z" fill="#e0823a"/>
    <path d="M14 30 H50 L46.5 21 H17.5 Z" fill="#b8652a"/>
    <rect x="21.5" y="7.5" width="21" height="27" rx="2" fill="#eef2ff"/><path d="M36.5 7.5 H40.5 Q42.5 7.5 42.5 9.5 V13.5 Z" fill="#c7d2fe"/>
    <rect x="25" y="13" width="10" height="1.8" rx=".9" fill="#94a3b8"/><rect x="25" y="17.5" width="14" height="1.6" rx=".8" fill="#cbd5e1"/>
    <rect x="25" y="21.4" width="14" height="1.6" rx=".8" fill="#cbd5e1"/><rect x="25" y="25.3" width="11" height="1.6" rx=".8" fill="#cbd5e1"/>
    <rect x="13.5" y="30" width="37" height="27" rx="2.6" fill="#f59e57"/><rect x="13.5" y="30" width="37" height="3.2" fill="#ffb878"/>
    <path d="M44 30 H50.5 V54.4 Q50.5 57 48 57 H44 Z" fill="#e0823a" opacity=".55"/>
    <circle cx="32" cy="44" r="8.2" fill="#ffcf4a"/><circle cx="32" cy="44" r="6.4" fill="#f5b400"/>
    <path d="M34.6 40.6 Q33.8 39.4 32 39.4 Q29.4 39.4 29.4 41.4 Q29.4 43.2 32 43.6 Q34.8 44 34.8 46.2 Q34.8 48.4 32 48.4 Q29.8 48.4 29 47 M32 37.8 V50" stroke="#fff7d6" stroke-width="1.7" fill="none" stroke-linecap="round"/>
    <path d="M3.6 57 Q3.6 45.2 15 45.2 Q26.4 45.2 26.4 57 Z" fill="#fbbf24"/><path d="M13.4 45.4 Q15 44.6 16.6 45.4 V56 H13.4 Z" fill="#fde68a"/>
    <path d="M6.4 52 Q7 48 10.4 46.6" stroke="#fff" stroke-width="1.4" fill="none" opacity=".55" stroke-linecap="round"/>
    <rect x="1.6" y="55.6" width="27" height="3.6" rx="1.8" fill="#f59e0b"/>
  </svg>`,
  neutralizada: `<svg viewBox="0 0 64 64">
    <ellipse cx="32" cy="59.5" rx="26" ry="2.4" fill="#000" opacity=".3"/>
    <rect x="15" y="36" width="4.2" height="20" fill="#a1a8b3"/><rect x="44.8" y="36" width="4.2" height="20" fill="#a1a8b3"/>
    <rect x="15" y="36" width="1.4" height="20" fill="#fff" opacity=".3"/><rect x="44.8" y="36" width="1.4" height="20" fill="#fff" opacity=".3"/>
    <rect x="10.6" y="54.6" width="13" height="3.6" rx="1.8" fill="#6b7280"/><rect x="40.4" y="54.6" width="13" height="3.6" rx="1.8" fill="#6b7280"/>
    <g clip-path="url(#cl-tabla)"><rect x="5" y="22" width="54" height="15" fill="#f5b400"/>
      <path d="M3 37 L11 22 H17 L9 37Z M17 37 L25 22 H31 L23 37Z M31 37 L39 22 H45 L37 37Z M45 37 L53 22 H59 L51 37Z M59 37 L67 22 H73 L65 37Z" fill="#2f2a3d"/>
      <rect x="5" y="22" width="54" height="2.6" fill="#fff" opacity=".25"/></g>
    <circle cx="11" cy="18.6" r="3.2" fill="#ff9f1a"/><circle cx="53" cy="18.6" r="3.2" fill="#ff9f1a"/>
    <circle cx="10.2" cy="17.8" r="1" fill="#fff" opacity=".7"/><circle cx="52.2" cy="17.8" r="1" fill="#fff" opacity=".7"/>
    <rect x="9.8" y="21" width="2.4" height="1.6" fill="#6b7280"/><rect x="51.8" y="21" width="2.4" height="1.6" fill="#6b7280"/>
  </svg>`,
};
ICONO.otro = `<svg viewBox="0 0 64 64">
  <rect x="11" y="14" width="42" height="40" rx="5" fill="#e8edf6"/><path d="M11 19 a5 5 0 0 1 5 -5 h32 a5 5 0 0 1 5 5 v6 H11z" fill="#7c8aa5"/>
  <rect x="20" y="9" width="4" height="10" rx="2" fill="#4b5870"/><rect x="40" y="9" width="4" height="10" rx="2" fill="#4b5870"/>
  <circle cx="32" cy="39" r="10" fill="none" stroke="#4b5870" stroke-width="3"/><path d="M32 33 v6 l4 3" fill="none" stroke="#4b5870" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/>
</svg>`;       // calendario con reloj: pendiente, en aprobación, etc.

// Definiciones compartidas (recortes), una sola vez en la página
const DEFS_SVG = `<svg width="0" height="0" style="position:absolute" aria-hidden="true"><defs>
  <clipPath id="cl-paragolpe"><rect x="7" y="47.5" width="50" height="9" rx="2"/></clipPath>
  <clipPath id="cl-tabla"><rect x="5" y="22" width="54" height="15" rx="3"/></clipPath>
  <clipPath id="cl-valla1"><rect x="6" y="44" width="70" height="14" rx="3"/></clipPath>
  <clipPath id="cl-valla2"><rect x="6" y="66" width="70" height="10" rx="3"/></clipPath>
</defs></svg>`;

// ---------------------------------------------------------------- escenas animadas (obra elegida, según estado)
const ESCENA = {
  // FINALIZADA: corte de cinta (una vez); después pasa el tránsito
  cinta: `<svg viewBox="0 0 120 80" class="cinta">
    <ellipse cx="60" cy="77" rx="54" ry="3" fill="#000" opacity=".35"/>
    <rect x="13" y="28" width="7" height="46" rx="2" fill="#a99cc8"/><rect x="100" y="28" width="7" height="46" rx="2" fill="#a99cc8"/>
    <rect x="14.4" y="29" width="2" height="44" fill="#fff" opacity=".35"/><rect x="101.4" y="29" width="2" height="44" fill="#fff" opacity=".35"/>
    <rect x="9" y="72" width="15" height="5" rx="2.5" fill="#7d71a6"/><rect x="96" y="72" width="15" height="5" rx="2.5" fill="#7d71a6"/>
    <circle cx="16.5" cy="24" r="6" fill="#e8436f"/><circle cx="103.5" cy="24" r="6" fill="#e8436f"/>
    <circle cx="14.6" cy="22.2" r="1.8" fill="#fff" opacity=".6"/><circle cx="101.6" cy="22.2" r="1.8" fill="#fff" opacity=".6"/>
    <g class="c-izq"><path d="M20 33 Q40 38.5 60.5 37.5 L60.5 42.5 Q40 43.5 20 38.5 Z" fill="#e11d48"/>
      <path d="M20 33 Q40 38.5 60.5 37.5 L60.5 38.8 Q40 39.8 20 34.4 Z" fill="#fb7185"/></g>
    <g class="c-der"><path d="M100 33 Q80 38.5 59.5 37.5 L59.5 42.5 Q80 43.5 100 38.5 Z" fill="#e11d48"/>
      <path d="M100 33 Q80 38.5 59.5 37.5 L59.5 38.8 Q80 39.8 100 34.4 Z" fill="#fb7185"/></g>
    <g class="tijera">
      <g class="hoja-a"><path d="M58.4 24 L60 46 L61.9 24 Q60.2 21.4 58.4 24Z" fill="#f5c518" stroke="#a37a00" stroke-width=".6"/>
        <path d="M59 22.6 L55.6 16.8" stroke="#f5c518" stroke-width="2.4"/><circle cx="54" cy="13.4" r="4" fill="none" stroke="#f5c518" stroke-width="2.6"/></g>
      <g class="hoja-b"><path d="M61.6 24 L60 46 L58.1 24 Q59.8 21.4 61.6 24Z" fill="#e0a800" stroke="#a37a00" stroke-width=".6"/>
        <path d="M61 22.6 L64.4 16.8" stroke="#e0a800" stroke-width="2.4"/><circle cx="66" cy="13.4" r="4" fill="none" stroke="#e0a800" stroke-width="2.6"/></g>
      <circle cx="60" cy="24" r="1.6" fill="#7a5c00"/>
    </g>
    <g class="destellos" fill="#ffd54a">
      <path d="M40 18 l1.5 4 4 1.5 -4 1.5 -1.5 4 -1.5 -4 -4 -1.5 4 -1.5z"/><path d="M82 12 l1.2 3.2 3.2 1.2 -3.2 1.2 -1.2 3.2 -1.2 -3.2 -3.2 -1.2 3.2 -1.2z"/>
      <path d="M74 50 l1 2.6 2.6 1 -2.6 1 -1 2.6 -1 -2.6 -2.6 -1 2.6 -1z"/><path d="M46 52 l.9 2.3 2.3 .9 -2.3 .9 -.9 2.3 -.9 -2.3 -2.3 -.9 2.3 -.9z"/>
      <rect x="51" y="8" width="3" height="3" rx=".6" fill="#22c55e" transform="rotate(20 52 9)"/><rect x="70" y="26" width="3" height="3" rx=".6" fill="#38bdf8" transform="rotate(-25 71 27)"/>
      <rect x="32" y="30" width="3" height="3" rx=".6" fill="#e8436f" transform="rotate(35 33 31)"/>
    </g>
  </svg>`,
  // LICITACIÓN: sobre que se abre, sale el contrato y una lapicera lo firma (en bucle)
  sobre: `<svg viewBox="0 0 120 100" class="sobre"><g class="s-todo">
    <ellipse cx="60" cy="96.5" rx="44" ry="3" fill="#000" opacity=".35"/>
    <rect x="18" y="50" width="84" height="44" rx="4" fill="#a8672f"/>
    <path class="s-solapa-ab" d="M18 50 L60 20 L102 50 Z" fill="#d9965a"/>
    <g class="s-doc">
      <rect x="30" y="52" width="60" height="41" rx="2" fill="#f8fafc"/>
      <rect x="36" y="57" width="26" height="3" rx="1.5" fill="#334155"/>
      <rect x="36" y="64" width="48" height="1.8" rx=".9" fill="#cbd5e1"/><rect x="36" y="69" width="44" height="1.8" rx=".9" fill="#cbd5e1"/>
      <rect x="36" y="74" width="46" height="1.8" rx=".9" fill="#cbd5e1"/><rect x="36" y="79" width="30" height="1.8" rx=".9" fill="#cbd5e1"/>
      <path d="M52 88.5 H86" stroke="#94a3b8" stroke-width=".9"/>
      <text x="36" y="88.6" font-size="5" fill="#64748b" font-family="system-ui,sans-serif">Firma</text>
      <path class="s-firma" pathLength="1" d="M54 86 c3 -7 5 5 8 -1 s3 -6 6 0 s4 4 7 -2 s3 1 7 -1" fill="none" stroke="#1d4ed8" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round"/>
    </g>
    <path d="M18 54 L60 76 L102 54 V90 a4 4 0 0 1 -4 4 H22 a4 4 0 0 1 -4 -4 Z" fill="#e3a66b"/>
    <path d="M19 92.5 L52 69.5 M101 92.5 L68 69.5" stroke="#c88a50" stroke-width="1.2"/>
    <g class="s-solapa-ce"><path d="M18 50 L60 78 L102 50 Z" fill="#d48f52"/><path d="M18 50 L60 78 L102 50 L99 50 L60 75.5 L21 50 Z" fill="#c07b40"/>
      <circle cx="60" cy="70" r="5.6" fill="#dc2626"/><circle cx="60" cy="70" r="3.1" fill="#b91c1c"/></g>
    <g class="s-lapicera"><g transform="rotate(35)">
      <path d="M0 0 L-2.3 -6.5 H2.3 Z" fill="#1e293b"/><rect x="-2.7" y="-31" width="5.4" height="25" rx="1.8" fill="#2563eb"/>
      <rect x="-2.7" y="-31" width="5.4" height="5.5" rx="1.8" fill="#f5b400"/><rect x="1" y="-27" width="1.3" height="13" rx=".6" fill="#cbd5e1"/></g></g>
    <g class="s-ok"><circle cx="100" cy="24" r="8.5" fill="#22c55e"/><path d="M95.8 24.2 L99 27.4 L104.6 20.8" stroke="#fff" stroke-width="2.4" fill="none" stroke-linecap="round" stroke-linejoin="round"/></g>
  </g></svg>`,
  // NEUTRALIZADA: valla y obrero que mira a los costados y se encoge de hombros (en bucle)
  valla: `<svg viewBox="0 0 124 100" class="valla">
    <ellipse cx="62" cy="96.5" rx="56" ry="3" fill="#000" opacity=".35"/>
    <rect x="15" y="50" width="5" height="44" fill="#a1a8b3"/><rect x="62" y="50" width="5" height="44" fill="#a1a8b3"/>
    <rect x="9.5" y="92" width="16" height="4" rx="2" fill="#6b7280"/><rect x="56.5" y="92" width="16" height="4" rx="2" fill="#6b7280"/>
    <g clip-path="url(#cl-valla1)"><rect x="6" y="44" width="70" height="14" fill="#f5b400"/>
      <path d="M2 58 L10 44 H17 L9 58Z M18 58 L26 44 H33 L25 58Z M34 58 L42 44 H49 L41 58Z M50 58 L58 44 H65 L57 58Z M66 58 L74 44 H81 L73 58Z" fill="#2f2a3d"/>
      <rect x="6" y="44" width="70" height="2.4" fill="#fff" opacity=".25"/></g>
    <g clip-path="url(#cl-valla2)"><rect x="6" y="66" width="70" height="10" fill="#f5b400"/>
      <path d="M0 76 L6 66 H13 L7 76Z M16 76 L22 66 H29 L23 76Z M32 76 L38 66 H45 L39 76Z M48 76 L54 66 H61 L55 76Z M64 76 L70 66 H77 L71 76Z" fill="#2f2a3d"/></g>
    <circle class="baliza" cx="13" cy="40" r="3.4" fill="#ff9f1a"/><circle class="baliza" cx="69" cy="40" r="3.4" fill="#ff9f1a"/>
    <rect x="11.8" y="43" width="2.4" height="1.6" fill="#6b7280"/><rect x="67.8" y="43" width="2.4" height="1.6" fill="#6b7280"/>
    <rect x="89" y="72" width="6" height="19" rx="2" fill="#1e3a5f"/><rect x="97" y="72" width="6" height="19" rx="2" fill="#1e3a5f"/>
    <rect x="87.6" y="89.4" width="8.4" height="5" rx="2" fill="#4a3426"/><rect x="96" y="89.4" width="8.4" height="5" rx="2" fill="#4a3426"/>
    <g class="o-arriba">
      <rect x="86" y="49" width="20" height="25" rx="4" fill="#64748b"/>
      <path d="M86 53 Q86 49 90 49 H93.6 V74 H86 Z M98.4 49 H102 Q106 49 106 53 V74 H98.4 Z" fill="#f97316"/>
      <rect x="86" y="61" width="7.6" height="2.2" fill="#fde047"/><rect x="98.4" y="61" width="7.6" height="2.2" fill="#fde047"/>
      <rect x="86" y="66.5" width="7.6" height="2.2" fill="#fde047"/><rect x="98.4" y="66.5" width="7.6" height="2.2" fill="#fde047"/>
      <g class="o-brazo-i"><path d="M87.5 52 L83.5 62" stroke="#f97316" stroke-width="5.2" stroke-linecap="round"/>
        <g class="o-ante-i"><path d="M83.5 62 L82 70.5" stroke="#64748b" stroke-width="4.4" stroke-linecap="round"/><circle cx="81.8" cy="72" r="2.7" fill="#f1c27d"/></g></g>
      <g class="o-brazo-d"><path d="M104.5 52 L108.5 62" stroke="#f97316" stroke-width="5.2" stroke-linecap="round"/>
        <g class="o-ante-d"><path d="M108.5 62 L110 70.5" stroke="#64748b" stroke-width="4.4" stroke-linecap="round"/><circle cx="110.2" cy="72" r="2.7" fill="#f1c27d"/></g></g>
      <g class="o-cabeza">
        <rect x="94" y="45" width="4" height="5" fill="#e0a96d"/>
        <circle cx="96" cy="39" r="7" fill="#f1c27d"/>
        <g class="o-ojos"><circle cx="93.5" cy="39.4" r="1.05" fill="#1f2937"/><circle cx="98.5" cy="39.4" r="1.05" fill="#1f2937"/></g>
        <g class="o-cejas"><path d="M92.2 36.6 h2.6 M97.2 36.6 h2.6" stroke="#5b4636" stroke-width=".95" stroke-linecap="round"/></g>
        <path d="M94.2 43.2 h3.6" stroke="#7c4a2d" stroke-width=".95" stroke-linecap="round"/>
        <path d="M88.4 35.6 Q88.4 27 96 27 Q103.6 27 103.6 35.6 Z" fill="#facc15"/>
        <rect x="86.4" y="34.6" width="19.2" height="2.6" rx="1.3" fill="#eab308"/><rect x="95.1" y="27.6" width="1.8" height="7" fill="#fde047"/>
      </g>
    </g>
    <g class="o-globo"><path d="M104 5 h15 a3 3 0 0 1 3 3 v10 a3 3 0 0 1 -3 3 h-8 l-4.5 4.5 v-4.5 h-2.5 a3 3 0 0 1 -3 -3 v-10 a3 3 0 0 1 3 -3z" fill="#f8fafc"/>
      <text class="o-preg" x="111.5" y="17.5" text-anchor="middle" font-size="11" font-weight="800" fill="#334155" font-family="system-ui,sans-serif">?</text>
      <text class="o-punt" x="111.5" y="15.5" text-anchor="middle" font-size="11" font-weight="800" fill="#334155" font-family="system-ui,sans-serif">…</text></g>
  </svg>`,
};

// Vehículos de perfil mirando a la derecha (para el tránsito de las obras finalizadas)
const RUEDA = (x, y, r) => `<g class="rueda"><circle cx="${x}" cy="${y}" r="${r}" fill="#111"/><circle cx="${x}" cy="${y}" r="${r * .42}" fill="#9ca3af"/><path d="M${x} ${y - r}v${2 * r}" stroke="#4b5563" stroke-width=".7"/></g>`;
const VEH = {
  auto: c => `<svg viewBox="0 0 44 20">
    <path d="M2 14 Q2 9.5 6.5 9 L13 8.5 L18.5 3.6 Q19.6 2.8 21.5 2.8 H30 Q32 2.8 33.5 4.6 L37 8.6 L40.5 9.2 Q43 9.8 43 13 V15.2 H2 Z" fill="${c}" stroke="#0b0d10" stroke-width=".8"/>
    <path d="M15.5 8.6 L19.8 4.6 H25 V8.6 Z M27 8.6 V4.6 H30.6 Q31.6 4.6 32.4 5.6 L34.6 8.6 Z" fill="#a8dcff" stroke="#0b0d10" stroke-width=".5"/>
    <rect x="40.4" y="10.6" width="2.5" height="1.8" rx=".6" fill="#fde68a"/><rect x="2" y="10.6" width="1.6" height="1.8" fill="#ef4444"/>
    ${RUEDA(11, 15.4, 3.6)}${RUEDA(34, 15.4, 3.6)}</svg>`,
  camion: c => `<svg viewBox="0 0 64 26">
    <rect x="1.5" y="2" width="41" height="17" rx="1.5" fill="#f1f5f9" stroke="#0b0d10" stroke-width=".8"/><rect x="1.5" y="12" width="41" height="2.4" fill="${c}"/>
    <rect x="2" y="19" width="59" height="2.4" fill="#374151"/>
    <path d="M44 19 V7.5 Q44 6 45.5 6 H54 Q55.5 6 56.4 7.2 L60.6 12.6 Q61.5 13.6 61.5 15 V19 Z" fill="${c}" stroke="#0b0d10" stroke-width=".8"/>
    <path d="M53.6 8 L57.8 12.8 H50.5 V8 Z" fill="#a8dcff" stroke="#0b0d10" stroke-width=".5"/><rect x="59.8" y="15.2" width="1.8" height="1.8" fill="#fde68a"/>
    ${RUEDA(9, 21.8, 3.4)}${RUEDA(16.4, 21.8, 3.4)}${RUEDA(37, 21.8, 3.4)}${RUEDA(54.5, 21.8, 3.4)}</svg>`,
};
// Tránsito: autos y camiones, todos del inicio al fin del tramo y a la misma velocidad (no se pisan).
// periodo: segundos que tarda cada uno en recorrer la obra; fase: demora de entrada (en pasadas)
const TRAFICO = [
  { tipo: 'auto', color: '#ef4444', periodo: 20, fase: 0 },
  { tipo: 'camion', color: '#2563eb', periodo: 20, fase: 1 / 6 },
  { tipo: 'auto', color: '#e5e7eb', periodo: 20, fase: 2 / 6 },
  { tipo: 'auto', color: '#3b82f6', periodo: 20, fase: 3 / 6 },
  { tipo: 'camion', color: '#16a34a', periodo: 20, fase: 4 / 6 },
  { tipo: 'auto', color: '#a855f7', periodo: 20, fase: 5 / 6 },
];
const CORTE_S = 2.6;          // duración del corte de cinta, antes de que empiece el tránsito
document.body.insertAdjacentHTML('afterbegin', DEFS_SVG);

// ---------------------------------------------------------------- mapa
let map;
try {
  map = new maplibregl.Map({ container: 'map', style: ESTILOS[fondo], bounds: D.vistaInicial || D.limites,
    fitBoundsOptions: { padding: pad() }, maxPitch: 0, dragRotate: false, touchPitch: false,
    pitchWithRotate: false, attributionControl: false });
} catch (e) {
  $('map').innerHTML = '<div class="aviso">No se pudo cargar MapLibre (sin conexión a unpkg.com).</div>';
  throw e;
}
map.touchZoomRotate.disableRotation(); map.keyboard.disableRotation();
map.addControl(new maplibregl.NavigationControl({ showCompass: false }), 'bottom-right');
map.addControl(new maplibregl.ScaleControl({ unit: 'metric', maxWidth: 110 }), 'bottom-right');
map.addControl(new maplibregl.AttributionControl({ compact: true }), 'bottom-right');

function pad() {
  const derecha = document.body.classList.contains('sin-panel') ? 50 : 400 + 50;
  return { top: PEST === 'convenios' ? 170 : 120, bottom: PEST === 'convenios' ? 135 : 70, left: 60, right: Math.min(derecha, innerWidth * 0.45) };
}

const SECUENCIA = [[0, 4, 3], [0.5, 4, 2.5], [1, 4, 2], [1.5, 4, 1.5], [2, 4, 1], [2.5, 4, 0.5], [3, 4, 0],
  [0, 0.5, 3, 3.5], [0, 1, 3, 3], [0, 1.5, 3, 2.5], [0, 2, 3, 2], [0, 2.5, 3, 1.5], [0, 3, 3, 1], [0, 3.5, 3, 0.5]];

function capas() {
  const ronda = { 'line-cap': 'round', 'line-join': 'round' };
  if (D.prov) {
    map.addSource('prov', { type: 'geojson', data: D.prov });
    map.addLayer({ id: 'prov-linea', type: 'line', source: 'prov',
      paint: { 'line-color': fondo === 'claro' ? '#475569' : '#cbd5e1', 'line-width': 0.8,
               'line-opacity': fondo === 'satelite' ? 0.35 : 0.6 } });
  }
  if (D.red) {
    map.addSource('red', { type: 'geojson', data: D.red });
    map.addLayer({ id: 'red', type: 'line', source: 'red', layout: ronda,
      paint: { 'line-color': fondo === 'claro' ? '#64748b' : '#94a3b8', 'line-width': 1.2, 'line-opacity': 0.6,
               'line-dasharray': [2, 2] } });
  }
  map.addSource('obras', { type: 'geojson', data: D.obras, promoteId: 'id' });
  map.addSource('avance', { type: 'geojson', data: { type: 'FeatureCollection', features: [] } });
  map.addSource('extremos', { type: 'geojson', data: D.extremos });
  map.addLayer({ id: 'o-sel', type: 'line', source: 'obras', layout: ronda, filter: ['==', ['get', 'id'], -1],
    paint: { 'line-color': fondo === 'claro' ? '#0f172a' : '#fff', 'line-width': 16, 'line-opacity': 0.9, 'line-blur': 2 } });
  map.addLayer({ id: 'o-halo', type: 'line', source: 'obras', layout: ronda,
    paint: { 'line-color': ['get', 'color'], 'line-blur': 8, 'line-width': ['case', ['boolean', ['feature-state', 'hover'], false], 26, 18],
             'line-opacity': 0.45 } });
  map.addLayer({ id: 'o-base', type: 'line', source: 'obras', layout: ronda,
    paint: { 'line-color': ['get', 'color'], 'line-width': 5, 'line-opacity': 0.55 } });
  map.addLayer({ id: 'o-flujo', type: 'line', source: 'obras', layout: { 'line-cap': 'butt', 'line-join': 'round' },
    paint: { 'line-color': ['get', 'color_claro'], 'line-width': 2.6, 'line-opacity': 0.9, 'line-dasharray': SECUENCIA[0] } });
  // Tramo ya "pavimentado" por el tren: asfalto con el color de la obra y línea central
  map.addLayer({ id: 'av-borde', type: 'line', source: 'avance', layout: ronda,
    paint: { 'line-color': ['get', 'color'], 'line-width': 9 } });
  map.addLayer({ id: 'av-asfalto', type: 'line', source: 'avance', layout: ronda,
    paint: { 'line-color': '#1f2329', 'line-width': 5.5 } });
  map.addLayer({ id: 'av-centro', type: 'line', source: 'avance', layout: { 'line-cap': 'butt' },
    paint: { 'line-color': '#fde68a', 'line-width': 1.2, 'line-dasharray': [3, 3] } });
  map.addLayer({ id: 'o-ext', type: 'circle', source: 'extremos',
    paint: { 'circle-radius': ['case', ['==', ['get', 'punto'], 1], 7.5, 5.5], 'circle-color': ['get', 'color'], 'circle-stroke-color': '#fff', 'circle-stroke-width': 2 } });
  // Capa invisible y ancha para que sea fácil pasar el mouse y hacer clic
  map.addLayer({ id: 'o-hit', type: 'line', source: 'obras', layout: ronda,
    paint: { 'line-color': '#000', 'line-width': 22, 'line-opacity': 0.001 } });
  resaltar();
  filtroMapa();
  map.getSource('avance').setData(ultimoTrazo);      // al cambiar el fondo se conserva el tramo pavimentado
}

function resaltar() {
  if (!map.getLayer('o-base')) return;
  // El flujo luminoso se mueve en todas las obras. Con una elegida, el resto queda atenuado (pero sigue animado).
  const op = (todas, elegida, resto) => sel == null ? todas : ['case', ['==', ['get', 'id'], sel], elegida, resto];
  map.setFilter('o-sel', ['==', ['get', 'id'], sel ?? -1]);
  map.setPaintProperty('o-base', 'line-opacity', op(0.6, 0.6, 0.25));
  map.setPaintProperty('o-halo', 'line-opacity', op(0.5, 0.55, 0.15));
  map.setPaintProperty('o-flujo', 'line-opacity', op(0.9, 0.95, 0.4));
  map.setPaintProperty('o-ext', 'circle-opacity', op(1, 1, 0.3));
  map.setPaintProperty('o-ext', 'circle-stroke-opacity', op(1, 1, 0.3));
}

map.on('style.load', () => { capas(); });

// Vista inicial: dentro de Streamlit el visor arranca en un cuadro chico y después pasa a pantalla completa.
// Por eso se vuelve a encuadrar cada vez que cambia el tamaño, hasta que el usuario mueve el mapa o elige una obra.
let vistaTocada = false;
function encuadreInicial() {
  if (vistaTocada) return;
  const c = map.getContainer();
  if (c.clientWidth < 400 || c.clientHeight < 300) return;        // todavía no tiene su tamaño final
  map.fitBounds(D.vistaInicial || D.limites, { padding: pad(), duration: 0 });
}
map.on('load', encuadreInicial);
map.on('resize', encuadreInicial);
try { new ResizeObserver(() => map.resize()).observe(map.getContainer()); } catch (e) { /* navegador viejo */ }
for (const ev of ['dragstart', 'zoomstart', 'rotatestart']) map.on(ev, e => { if (e.originalEvent) vistaTocada = true; });
let vigilancia = null;
function cambiarFondo(f) {
  fondo = f;
  document.querySelectorAll('[data-fondo]').forEach(b => b.classList.toggle('on', b.dataset.fondo === f));
  map.setStyle(ESTILOS[f], { diff: false });
  vigilar();
}
function vigilar() {             // si el mapa oscuro o claro no carga (sin conexión al servidor), se vuelve al satélite
  clearTimeout(vigilancia);
  if (fondo !== 'satelite') vigilancia = setTimeout(() => { if (!map.getLayer('o-base')) cambiarFondo('satelite'); }, 8000);
}
document.querySelectorAll('[data-fondo]').forEach(b => {
  b.classList.toggle('on', b.dataset.fondo === fondo);
  b.onclick = () => b.dataset.fondo !== fondo && cambiarFondo(b.dataset.fondo);
});
vigilar();

// ---------------------------------------------------------------- animación de la obra elegida, según su estado
//   ejecución    → tren de 3 máquinas que va dejando el tramo pavimentado
//   finalizada   → corte de cinta al inicio, tramo asfaltado y tránsito de autos y camiones
//   licitación   → sobre que se abre, sale el contrato y una lapicera lo firma (centrado en el tramo)
//   neutralizada → valla y obrero que mira a los costados y se encoge de hombros (centrado en el tramo)
let ESC = null;   // { id, tipo, t0, grupos: [{ cam, maq, veh, cinta } por tramo], unicos: [marcadores de la obra] }
let t0 = performance.now(), ultimoAvance = 0, paso = -1;
const VACIO_FC = { type: 'FeatureCollection', features: [] };
let ultimoTrazo = VACIO_FC;
const tiempo = () => (performance.now() - t0) / 1000;

function marcador(html, clase, anchor, offset) {
  const el = document.createElement('div'); el.className = clase;
  el.innerHTML = `<div>${html}</div>`;
  const mk = new maplibregl.Marker({ element: el, anchor: anchor || 'center', offset: offset || [0, 0] });
  return { el, inner: el.firstChild, mk };
}
function marcadores() {
  if (!ESC) return [];
  return [...ESC.unicos, ...ESC.grupos.flatMap(g => [...(g.maq || []), ...(g.veh || []), ...(g.cinta ? [g.cinta] : [])])];
}
function pavimento(features) {
  ultimoTrazo = { type: 'FeatureCollection', features };
  const s = map.getSource('avance'); if (s) s.setData(ultimoTrazo);
}
function quitarEscena() {
  marcadores().forEach(m => m.mk.remove());
  ESC = null;
  pavimento([]);
}
function crearEscena(id) {
  quitarEscena();
  const p = PORID[id], tramos = (CAM[id] || []).filter(k => k.len);
  ESC = { id, tipo: p.tipo, t0: tiempo(), grupos: [], unicos: [] };
  if (!tramos.length || p.tipo === 'otro') {         // obra puntual o estado sin escena: un dibujo fijo por punto o tramo
    const [html, clase] = p.tipo === 'neutralizada' ? [ESCENA.valla, 'e-valla'] : p.tipo === 'licitacion' ? [ESCENA.sobre, 'e-sobre'] : [ICONO[p.tipo], 'e-icono'];
    ESC.unicos = (CAM[id] || []).map(cam => {
      const m = marcador(html, 'escena-m ' + clase, 'bottom', [0, -8]);
      m.mk.setLngLat(puntoEn(cam, cam.len / 2)).addTo(map);
      return m;
    });
    return;
  }
  const oculto = (m, ll) => { m.inner.style.opacity = 0; m.mk.setLngLat(ll).addTo(map); return m; };
  if (p.tipo === 'ejecucion') {                      // un tren en cada tramo
    ESC.grupos = tramos.map(cam => ({ cam, maq: TREN.map(t => oculto(marcador(SVG[t], 'maq'), cam.c[0])) }));
  } else if (p.tipo === 'finalizada') {              // cinta y tránsito en cada tramo; todos asfaltados
    ESC.grupos = tramos.map(cam => {
      const cinta = marcador(ESCENA.cinta, 'escena-m e-cinta', 'bottom', [0, 6]);
      cinta.mk.setLngLat(cam.c[0]).addTo(map);
      const veh = TRAFICO.map(v => oculto(Object.assign(marcador(VEH[v.tipo](v.color), 'veh v-' + v.tipo), v), cam.c[0]));
      return { cam, cinta, veh };
    });
    pavimento(tramos.map(cam => ({ type: 'Feature', properties: { id, color: p.color },
                                   geometry: { type: 'LineString', coordinates: cam.c } })));
  } else if (p.tipo === 'licitacion' || p.tipo === 'neutralizada') {   // uno por obra, en su tramo más largo
    const mayor = tramos.reduce((a, b) => (b.len > a.len ? b : a));
    const e = p.tipo === 'licitacion' ? marcador(ESCENA.sobre, 'escena-m e-sobre', 'center')
                                      : marcador(ESCENA.valla, 'escena-m e-valla', 'center');
    e.mk.setLngLat(puntoEn(mayor, mayor.len / 2)).addTo(map);
    ESC.unicos = [e];
  }
}

function mPorPx(lat) { return 40075016.686 * Math.cos(lat * rad) / (512 * 2 ** map.getZoom()); }
function orientar(m, cam, d, sentido, e, carrilPx) {   // gira el dibujo según el tramo (siempre "de pie")
  const a = map.project(puntoEn(cam, d - e * sentido)), b = map.project(puntoEn(cam, d + e * sentido));
  let ang = Math.atan2(b.y - a.y, b.x - a.x) * 180 / Math.PI, voltear = 1;
  if (ang > 90 || ang < -90) { voltear = -1; ang = ang > 0 ? ang - 180 : ang + 180; }
  m.inner.style.transform = `rotate(${ang.toFixed(1)}deg)` + (carrilPx ? ` translateY(${(carrilPx * voltear).toFixed(1)}px)` : '') +
                            ` scaleX(${voltear})`;
  m.mk.setLngLat(puntoEn(cam, d));
}

function moverTren(t, k) {
  const ciclo = ((t - ESC.t0) % (CICLO_S + PAUSA_S));          // el tren arranca desde el inicio al elegirla
  const f = Math.min(1, ciclo / CICLO_S);
  const atenuar = ciclo > CICLO_S ? 0 : 1;                     // en la pausa final, se desvanecen
  const color = PORID[ESC.id].color, avance = [];
  for (const { cam, maq } of ESC.grupos) {
    const medio = puntoEn(cam, cam.len / 2);
    const sepKm = SEPARACION_PX * k * mPorPx(medio[1]) / 1000;
    const completo = sepKm * 2.4 < cam.len * 0.8;             // si el tramo se ve muy chico, sólo el rodillo
    const largo = completo ? cam.len + sepKm * 2 : cam.len;    // el tren entra y sale entero
    const dRod = f * largo - (completo ? sepKm * 2 : 0);
    maq.forEach((m, j) => {
      const d = dRod + (2 - j) * sepKm;                        // j=0 fresadora (adelante) … j=2 rodillo
      const dentro = d >= 0 && d <= cam.len && (completo || j === 2);
      m.inner.style.opacity = dentro ? atenuar : 0;
      if (dentro) orientar(m, cam, d, 1, Math.max(cam.len * 0.002, sepKm * 0.15), 0);
    });
    if (dRod > 0) avance.push({ type: 'Feature', properties: { id: ESC.id, color },
      geometry: { type: 'LineString', coordinates: hasta(cam, Math.min(dRod, cam.len)) } });
  }
  return avance;
}

function moverTrafico(t, k) {
  const tt = t - ESC.t0 - CORTE_S;                             // el tránsito arranca después del corte de cinta
  for (const { cam, veh } of ESC.grupos) {
    const e = Math.max(cam.len * 0.002, 12 * k * mPorPx(cam.c[0][1]) / 1000);
    veh.forEach(v => {
      let f = tt / v.periodo - v.fase;
      if (tt < 0 || f < 0) { v.inner.style.opacity = 0; return; }
      f %= 1;
      v.inner.style.opacity = Math.min(1, Math.min(f, 1 - f) / 0.04);   // aparecen y desaparecen en los extremos
      orientar(v, cam, f * cam.len, 1, e, 0);                 // sobre el eje del tramo
    });
  }
}

function cuadro(ahora) {
  requestAnimationFrame(cuadro);
  if (!map.getLayer || !map.getLayer('o-flujo')) return;
  const t = (ahora - t0) / 1000;
  // 1) flujo luminoso sobre el vector de todas las obras (siempre)
  const p = Math.floor(t * 18) % SECUENCIA.length;
  if (p !== paso) { paso = p; map.setPaintProperty('o-flujo', 'line-dasharray', SECUENCIA[p]); }
  // 2) escena de la obra elegida (sólo con "Animación" prendido)
  if (sel == null || !CAM[sel] || !animar) { if (ESC) quitarEscena(); return; }
  if (!ESC || ESC.id !== sel) {                     // arranca cuando la cámara terminó de llegar a la obra
    if (map.isMoving()) return;
    crearEscena(sel);
  }
  if (!largoObra(sel)) return;
  const k = Math.max(0.55, Math.min(1.15, 0.55 + (map.getZoom() - 4) * 0.11));
  marcadores().forEach(m => m.el.style.setProperty('--k', k));
  if (ESC.tipo === 'ejecucion') {
    const avance = moverTren(t, k);
    if (ahora - ultimoAvance > 60) { ultimoAvance = ahora; pavimento(avance); }   // ~16 veces por segundo
  } else if (ESC.tipo === 'finalizada') moverTrafico(t, k);
}
requestAnimationFrame(cuadro);

// Botón "Animación": oculta o muestra la escena de la obra elegida (el flujo del vector sigue siempre)
$('b-anim').onclick = () => {
  animar = !animar;
  $('b-anim').classList.toggle('on', animar);
  quitarEscena();                          // al volver a prenderla, arranca desde el principio
};

// ---------------------------------------------------------------- interacción con el mapa
const tip = $('tip');
let hoverId = null;
function marcar(id) {
  if (!map.getSource('obras')) { hoverId = null; return; }    // mientras cambia el fondo
  if (hoverId != null) map.setFeatureState({ source: 'obras', id: hoverId }, { hover: false });
  hoverId = id;
  if (id != null) map.setFeatureState({ source: 'obras', id }, { hover: true });
}
for (const capa of ['o-hit', 'o-ext']) {      // la línea y los extremos (o el punto, en obras puntuales)
map.on('mousemove', capa, e => {
  const p = PORID[e.features[0].properties.id];
  marcar(p.id); map.getCanvas().style.cursor = 'pointer';
  tip.innerHTML = `<b>${esc(p.obra)}</b><br>${esc(p.ruta_etq)}${p.n_tramos > 1 && p.grupo !== 'convenios' ? ` (${cuantos(p)})` : ''} · ${largo(p)} · ` +
    `<span style="color:${p.color};font-weight:700">${esc(p.estado)}</span>` +
    (p.avance == null ? '' : ` · ${num(p.avance, 1)} %`);
  tip.style.left = (e.point.x + 14) + 'px'; tip.style.top = (e.point.y + 12) + 'px'; tip.style.display = 'block';
});
map.on('mouseleave', capa, () => { marcar(null); map.getCanvas().style.cursor = ''; tip.style.display = 'none'; });
map.on('click', capa, e => { if (e.originalEvent.elegida) return; e.originalEvent.elegida = true; elegir(e.features[0].properties.id); });
}

const esPuntual = p => (D.tramos[p.id] || []).every(t => t.puntual);
const cuantos = p => p.n_tramos + (esPuntual(p) ? ' puntos' : ' tramos');
// Convenios: sin longitud, sólo progresivas
function largo(p) {
  if (p.grupo !== 'convenios') return num(p.km) + ' km';
  if (p.n_tramos > 1) return cuantos(p);
  const t = D.tramos[p.id][0];
  return prog(t.prog_ini) + (t.puntual ? '' : ' a ' + prog(t.prog_fin));
}
const kmTotal = () => PEST === 'convenios' ? '' : ` · ${num(VISIBLES.reduce((s, f) => s + (f.properties.km || 0), 0))} km`;
function caja(ids) {
  let c = null;
  for (const id of ids) for (const k of CAM[id] || []) for (const [x, y] of k.c) {
    if (!c) c = [x, y, x, y]; else { c[0] = Math.min(c[0], x); c[1] = Math.min(c[1], y); c[2] = Math.max(c[2], x); c[3] = Math.max(c[3], y); }
  }
  return c && [[c[0], c[1]], [c[2], c[3]]];
}
function encuadrar(ids, maxZoom) {
  const c = caja(ids); if (!c) return;
  map.fitBounds(c, { padding: pad(), maxZoom: maxZoom || 12, duration: 1400, essential: true });
}
$('b-todo').onclick = () => { elegir(null); encuadrar(VISIBLES.map(f => f.properties.id), 8); };
function vistaInicial() {          // sin filtros: la vista de Córdoba; con filtros: las obras filtradas
  if (PEST === 'priorizadas' && D.vistaInicial && !FIL.estado && !FIL.distrito) map.fitBounds(D.vistaInicial, { padding: pad(), duration: 1400, essential: true });
  else if (VISIBLES.length) encuadrar(VISIBLES.map(f => f.properties.id), PEST === 'convenios' ? 12 : 8);
}

// ---------------------------------------------------------------- panel
function datoFila(k, v) { return v === '' || v == null ? '' : `<tr><td>${esc(k)}</td><td>${v}</td></tr>`; }

const MESES = ['enero', 'febrero', 'marzo', 'abril', 'mayo', 'junio', 'julio', 'agosto', 'septiembre', 'octubre', 'noviembre', 'diciembre'];
const MES3 = ['ene', 'feb', 'mar', 'abr', 'may', 'jun', 'jul', 'ago', 'sep', 'oct', 'nov', 'dic'];
function partes(iso) { const m = /^(\d{4})-(\d{2})-(\d{2})/.exec(iso || ''); return m ? [+m[1], +m[2], +m[3]] : null; }
function fechaLarga(iso) {          // '2027-07-01' -> 'Julio 2027' · '2026-09-18' -> '18 de septiembre 2026'
  const p = partes(iso); if (!p) return '';
  const t = p[2] === 1 ? `${MESES[p[1] - 1]} ${p[0]}` : `${p[2]} de ${MESES[p[1] - 1]} ${p[0]}`;
  return t[0].toUpperCase() + t.slice(1);
}
function fechaCorta(iso) {          // '2026-09-01' -> 'sep 26'
  const p = partes(iso); if (!p) return 's/f';
  return (p[2] === 1 ? '' : p[2] + ' ') + `${MES3[p[1] - 1]} ${String(p[0]).slice(2)}`;
}
const finObra = p => fechaLarga(p.fecha_fin) || p.fecha_fin_txt || '';

// ---------------------------------------------------------------- anillo de avance físico (20 segmentos)
const SEGMENTOS = 20;
function anillo(pct, color) {
  const llenos = pct == null ? 0 : Math.round(Math.max(0, Math.min(100, pct)) / (100 / SEGMENTOS));
  let s = `<svg viewBox="0 0 120 120" role="img" aria-label="Avance físico ${pct == null ? 'sin dato' : num(pct, 1) + ' %'}">`;
  for (let i = 0; i < SEGMENTOS; i++) {
    s += `<rect class="seg" data-lleno="${i < llenos ? 1 : 0}" x="54.5" y="8.5" width="11" height="11" rx="2.6"
            transform="rotate(${i * 360 / SEGMENTOS} 60 60)" fill="rgba(255,255,255,.14)"
            style="transition-delay:${i * 35}ms"/>`;
  }
  s += `<text class="pct" x="60" y="61" text-anchor="middle" dominant-baseline="middle">${pct == null ? '–' : num(pct, 1) + '%'}</text></svg>`;
  return s;
}
function llenarAnillo(color) {      // se llenan de a uno, como una carga
  requestAnimationFrame(() => requestAnimationFrame(() =>
    document.querySelectorAll('.anillo .seg[data-lleno="1"]').forEach(r => r.setAttribute('fill', color))));
}

// ---------------------------------------------------------------- lista de obras
function lista() {
  pararTL();
  document.body.classList.remove('en-detalle');
  const conv = PEST === 'convenios';
  let h = VISIBLES.length
    ? `<p class="resumen">${VISIBLES.length} obras${kmTotal()} · ${conv ? 'elegí una para ver sus datos' : 'elegí una para ver su animación y su avance'}</p>`
    : '<p class="vacio">Ninguna obra con esos filtros.</p>';
  for (const f of VISIBLES) {
    const p = f.properties, docs = D.media[p.id] || [];
    const ult = [...docs].reverse().find(d => d.thumb);
    h += `<div class="tarjeta" data-id="${p.id}" style="--c:${p.color}">
      <div class="mini" style="${ult ? `background-image:url('${esc(ult.thumb)}')` : ''}">${ult ? '' : ICONO[p.tipo] || ICONO.otro}</div>
      <div style="flex:1;min-width:0"><div class="t">${esc(p.obra)}</div>
        <div class="m">${esc(p.ruta_etq)} · ${largo(p)}${p.n_tramos > 1 && !conv ? ` · ${cuantos(p)}` : ''} · <b style="color:${p.color}">${esc(p.estado)}</b></div>
        ${conv ? `<div class="m una">${esc(p.distrito)}</div><div class="m una" title="${esc(p.convenio)}">${esc(p.convenio || 'Convenio s/d')}</div>` : `
        <div class="m">${p.avance == null ? 'Avance s/d' : 'Avance ' + num(p.avance, 1) + ' %'} · 🖼 ${p.n_docs}${p.ultima ? ' · últ. ' + fechaCorta(p.ultima) : ''}</div>
        <div class="mini-barra"><i style="width:${Math.max(0, Math.min(100, p.avance || 0))}%;background:${p.color}"></i></div>`}</div></div>`;
  }
  $('cuerpo').innerHTML = h;
  activarLupas();
  document.querySelectorAll('.tarjeta').forEach(t => {
    const id = +t.dataset.id;
    t.onclick = () => elegir(id);
    t.onmouseenter = () => marcar(id); t.onmouseleave = () => marcar(null);
  });
}

// ---------------------------------------------------------------- documento del convenio (lupa)
function botonDoc(p) {
  return !p.doc_link ? '' : `<button class="lupa-doc" data-doc="${p.id}" title="Ver el convenio (PDF)" aria-label="Ver el convenio ${esc(p.convenio)} en PDF">
    <svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><circle cx="6.7" cy="6.7" r="4.7"/><path d="M10.3 10.3 L14.4 14.4"/></svg></button>`;
}
function activarLupas() {
  document.querySelectorAll('.lupa-doc').forEach(b => b.onclick = e => { e.stopPropagation(); abrirDoc(+b.dataset.doc); });
}
function abrirDoc(id) {
  const p = PORID[id];
  pararTL();
  LB = { items: [{ pdf: true, embed: p.doc_embed, link: p.doc_link, titulo: p.convenio }], i: 0 };
  mostrar(); $('lb').classList.add('on');
}
const prog = v => v == null ? '–' : 'Km ' + (+v).toLocaleString('es-AR', { minimumFractionDigits: 2, maximumFractionDigits: 2 });
function detalleConvenio(p, tramos) {
  const varios = tramos.length > 1, t0 = tramos[0] || {}, puntos = esPuntual(p);
  const iguales = tramos.every(t => t.tramo === t0.tramo), dato = v => esc(v || '–');
  const rectas = tramos.filter(t => t.trazado === 'recta').map(t => t.sigla + ' ' + t.ruta_txt);
  const clave = (k, v) => `<div><div class="k">${k}</div><div class="v">${v}</div></div>`;
  return `<div><span class="chip" style="background:${p.color};color:#111">${esc(p.estado || 'Sin estado')}</span>
      <span class="chip">${esc(p.ruta_etq)}</span></div>
    <div class="det-titulo">${esc(p.obra)}</div>
    <div class="resumen-obra"><div class="claves fila">
      ${varios ? clave(puntos ? 'Puntos' : 'Tramos', tramos.length) : clave('Prog. Inicial:', prog(t0.prog_ini)) + clave('Prog. Final:', prog(t0.prog_fin))}</div></div>
    <table class="datos">${datoFila('Distrito', dato(p.distrito))}${datoFila('Ruta', esc(p.ruta_etq))}
      ${datoFila('Tipo de obra:', dato(p.tipo_obra))}${iguales ? datoFila('Tramo', dato(p.tramo)) : ''}
      ${datoFila('Tipo de convenio', dato(p.tipo_convenio))}
      ${datoFila('Último convenio', `<div class="conv"><span>${dato(p.convenio)}</span>${botonDoc(p)}</div>`)}
      ${datoFila('Estado', p.estado ? `<span class="punto" style="background:${p.color}"></span>${esc(p.estado)}` : '')}
      ${rectas.length ? datoFila('Trazado', `línea recta en ${esc([...new Set(rectas)].join(', '))} (no se pudo trazar sobre la red)`) : ''}</table>
    ${varios ? `<div class="tl-tit"><b>${puntos ? 'Puntos' : 'Tramos'}</b><span>${cuantos(p)} · tocá uno para verlo</span></div>
      <div class="tramos">${tramos.map((t, k) => `<div class="tramo-it" data-k="${k}" style="--c:${p.color}">
        <div class="tramo-cab"><span class="chip">${esc(t.sigla + ' ' + t.ruta_txt)}</span></div>
        ${iguales || !t.tramo ? '' : `<div class="tramo-t">${esc(t.tramo)}</div>`}
        <div class="tramo-s">Prog. Inicial: ${prog(t.prog_ini)}${t.puntual ? '' : ` · Prog. Final: ${prog(t.prog_fin)}`}</div></div>`).join('')}</div>` : ''}
    <div id="avance-img"></div>`;
}
function activarTramos(id) {                                  // tocar un tramo lo encuadra
  document.querySelectorAll('.tramo-it').forEach(el => {
    const cam = CAM[id][+el.dataset.k];
    el.onclick = () => {
      document.querySelectorAll('.tramo-it').forEach(x => x.classList.toggle('on', x === el));
      if (!cam) return;
      const xs = cam.c.map(c => c[0]), ys = cam.c.map(c => c[1]);
      map.fitBounds([[Math.min(...xs), Math.min(...ys)], [Math.max(...xs), Math.max(...ys)]],
                    { padding: pad(), maxZoom: PEST === 'convenios' ? 15 : 12, duration: 1200, essential: true });
    };
  });
}

// ---------------------------------------------------------------- detalle de la obra
function detalle(id) {
  pararTL();
  const p = PORID[id], docs = D.media[id] || [];
  $('volver').innerHTML = '<button class="btn" id="b-volver" title="Volver a la lista">‹</button>';
  $('b-volver').onclick = () => { elegir(null); vistaInicial(); };
  document.body.classList.add('en-detalle');
  $('cuerpo').scrollTop = 0;
  const tramos = D.tramos[id] || [];
  if (p.grupo === 'convenios') {
    $('panel-tit').textContent = `Convenio · ID OBRA ${p.id_vis}`;
    $('cuerpo').innerHTML = detalleConvenio(p, tramos);
    activarLupas();
    activarTramos(id);
    lineaTiempo(id, p, docs);
    return;
  }
  $('panel-tit').textContent = `ID SIGO ${id}`;
  const fin = finObra(p), varios = tramos.length > 1;
  const rectas = tramos.filter(t => t.trazado === 'recta').map(t => t.sigla + ' ' + (t.ruta_txt || t.ruta));
  let h = `<div><span class="chip" style="background:${p.color};color:#111">${esc(p.estado || 'Sin estado')}</span>
             <span class="chip">${esc(p.ruta_etq)}</span></div>
    <div class="det-titulo">${esc(p.obra)}</div>
    <div class="resumen-obra">
      <div class="anillo"><div class="rot">% de avance</div>${anillo(p.avance, p.color)}</div>
      <div class="claves">
        <div><div class="k">Fecha de finalización</div><div class="v">${esc(fin || '–')}</div></div>
        <div><div class="k">Longitud</div><div class="v">${p.km == null ? '–' : num(p.km, 2) + ' km'}</div></div>
      </div>
    </div>
    <table class="datos">${datoFila('Distrito', esc(p.distrito))}${datoFila('ID SIGO', esc(id))}
      ${datoFila('Ruta', esc(p.ruta_etq))}${datoFila('Obra', esc(p.obra))}
      ${varios ? '' : datoFila('Tramo', esc(p.tramo)) + datoFila('Sección', esc(p.seccion))}
      ${datoFila('Estado', p.estado ? `<span class="punto" style="background:${p.color}"></span>${esc(p.estado)}` : '')}
      ${rectas.length ? datoFila('Trazado', `línea recta en ${esc(rectas.join(', '))} (la ruta no está en la red)`) : ''}</table>
    ${varios ? `<div class="tl-tit"><b>Tramos</b><span>${tramos.length} tramos · tocá uno para verlo</span></div>
      <div class="tramos">${tramos.map((t, k) => `<div class="tramo-it" data-k="${k}" style="--c:${p.color}">
        <div class="tramo-cab"><span class="chip">${esc(t.sigla + ' ' + (t.ruta_txt || t.ruta))}</span>${t.km == null ? '' : `<span class="tramo-km">${num(t.km, 2)} km</span>`}</div>
        ${t.tramo ? `<div class="tramo-t">${esc(t.tramo)}</div>` : ''}${t.seccion ? `<div class="tramo-s">${esc(t.seccion)}</div>` : ''}</div>`).join('')}</div>` : ''}
    <div id="avance-img"></div>`;
  $('cuerpo').innerHTML = h;
  activarTramos(id);
  llenarAnillo(p.color);
  lineaTiempo(id, p, docs);
}

// ---------------------------------------------------------------- imágenes de avance con barra temporal
let TL = null;
function pararTL() {
  if (TL && TL.timer) clearInterval(TL.timer);
  if (TL) TL.timer = null;
  const b = $('tl-play'); if (b) b.textContent = '▶';
}
function lineaTiempo(id, p, docs) {
  const caja = $('avance-img');
  if (!docs.length) {
    caja.innerHTML = `<div class="tl-tit"><b>Avance en imágenes</b></div>
      <div class="sin-img">${ICONO[p.tipo] || ICONO.otro}<div>Esta obra todavía no tiene imágenes ni videos de avance cargados.</div></div>`;
    return;
  }
  // Agrupar por fecha (ya vienen ordenadas; las que no tienen fecha, al final)
  const grupos = [];
  docs.forEach((d, i) => {
    const k = d.fecha || '';
    let g = grupos[grupos.length - 1];
    if (!g || g.fecha !== k) { g = { fecha: k, items: [] }; grupos.push(g); }
    g.items.push(Object.assign({ i }, d));
  });
  const n = grupos.length, ult = n - 1;
  const clase = k => k === 1 ? 'n1' : k <= 4 ? 'n' + k : 'muchas';
  // Etiquetas: como mucho 5 (primera, última y algunas intermedias), para que no se pisen
  const salto = Math.max(1, Math.ceil((n - 1) / 4));
  const conEtq = new Set([0, ult]);
  for (let gi = salto; gi < ult; gi += salto) if (ult - gi >= salto * 0.75) conEtq.add(gi);
  const pos = g => n > 1 ? (g / (n - 1)) * 100 : 0;
  let h = `<div class="tl-tit"><b>Avance en imágenes</b>
      <span>${docs.length} archivo${docs.length > 1 ? 's' : ''} · ${n} fecha${n > 1 ? 's' : ''}</span></div>
    <div class="escena"><div class="sello" id="sello"></div>
      ${grupos.map((g, gi) => `<div class="capa ${clase(g.items.length)}" data-g="${gi}">${g.items.map(it =>
        `<div class="cel" data-i="${it.i}">${it.thumb ? `<img src="${esc(it.thumb)}" alt="">` : ''}<span class="lupa">⤢ ver</span></div>`).join('')}</div>`).join('')}
    </div>`;
  if (n > 1) {
    h += `<div class="tl" style="--c:${p.color}"><div class="tl-fila">
        <button class="btn" id="tl-ant" title="Fecha anterior">‹</button>
        <button class="btn" id="tl-play" title="Recorrer las fechas">▶</button>
        <div class="tl-pista"><div class="tl-riel"><div class="tl-hecho" id="tl-hecho"></div>
          ${grupos.map((g, gi) => `<div class="tl-marca" style="left:${pos(gi)}%"></div>` +
            (conEtq.has(gi)
              ? `<div class="tl-etq ${gi === 0 ? 'borde-i' : gi === ult ? 'borde-d' : ''}" data-g="${gi}" style="left:${pos(gi)}%">${fechaCorta(g.fecha)}</div>` : '')).join('')}
          </div>
          <input type="range" id="tl-rango" min="0" max="${ult}" step="1" value="${ult}" aria-label="Fecha de las imágenes"></div>
        <button class="btn" id="tl-sig" title="Fecha siguiente">›</button></div></div>`;
  }
  caja.innerHTML = h;
  TL = { id, grupos, g: ult, timer: null };
  caja.querySelectorAll('.cel').forEach(c => {
    c.onclick = () => abrir(id, +c.dataset.i);
    const img = c.querySelector('img');
    if (img) img.onerror = () => { img.remove(); c.insertAdjacentHTML('afterbegin', `<div class="falla">No se pudo mostrar.<br>¿Está compartida como "Cualquier persona con el enlace"?<a href="${esc(docs[+c.dataset.i].link)}" target="_blank" onclick="event.stopPropagation()">Abrir en Drive ↗</a></div>`); };
  });
  if (n > 1) {
    $('tl-rango').oninput = e => { pararTL(); irA(+e.target.value); };
    $('tl-ant').onclick = () => { pararTL(); irA(TL.g - 1); };
    $('tl-sig').onclick = () => { pararTL(); irA(TL.g + 1); };
    caja.querySelectorAll('.tl-etq').forEach(e => e.onclick = () => { pararTL(); irA(+e.dataset.g); });
    $('tl-play').onclick = () => {
      if (TL.timer) { pararTL(); return; }
      if (TL.g >= ult) irA(0);                          // desde el final, vuelve a empezar
      $('tl-play').textContent = '⏸';
      TL.timer = setInterval(() => { if (TL.g >= ult) pararTL(); else irA(TL.g + 1); }, 2200);
    };
  }
  irA(ult);                                             // arranca en la fecha más reciente
}
function irA(g) {
  const n = TL.grupos.length;
  g = Math.max(0, Math.min(n - 1, g));
  TL.g = g;
  document.querySelectorAll('.capa').forEach(c => c.classList.toggle('on', +c.dataset.g === g));
  const gr = TL.grupos[g];
  $('sello').textContent = (fechaLarga(gr.fecha) || 'Sin fecha') + (gr.items.length > 1 ? ` · ${gr.items.length} archivos` : '');
  if (n > 1) {
    $('tl-rango').value = g;
    $('tl-hecho').style.width = (g / (n - 1) * 100) + '%';
    document.querySelectorAll('.tl-etq').forEach(e => e.classList.toggle('on', +e.dataset.g === g));
    $('tl-ant').disabled = g === 0; $('tl-sig').disabled = g === n - 1;
  }
}

function elegir(id) {
  if (id != null) vistaTocada = true;
  if (id !== sel) quitarEscena();
  sel = id;
  resaltar();
  if (id == null) { lista(); return; }
  document.body.classList.remove('sin-panel');
  detalle(id);
  encuadrar([id], PEST === 'convenios' ? 15 : 11);        // los convenios incluyen tramos muy cortos
}
$('b-cerrar').onclick = () => { document.body.classList.add('sin-panel'); };
$('b-abrir').onclick = () => { document.body.classList.remove('sin-panel'); };

// ---------------------------------------------------------------- visor ampliado (imágenes y videos juntos, por fecha)
let LB = null;
function abrir(id, i) { pararTL(); LB = { items: D.media[id] || [], i }; mostrar(); $('lb').classList.add('on'); }
function mostrar() {
  const { items, i } = LB, it = items[i];
  if (it.pdf) {                                         // PDF del convenio
    $('lb-medio').innerHTML = `<iframe class="pdf" src="${esc(it.embed)}" title="${esc(it.titulo)}" allow="fullscreen" allowfullscreen></iframe>`;
    $('lb-pie').innerHTML = `<b>${esc(it.titulo)}</b><a href="${esc(it.link)}" target="_blank" rel="noopener">Abrir en Drive ↗</a>`;
    $('lb-ant').style.visibility = $('lb-sig').style.visibility = 'hidden';
    return;
  }
  // El visor de Drive (/preview) muestra tanto imágenes como videos
  $('lb-medio').innerHTML = it.embed
    ? `<iframe src="${esc(it.embed)}" allow="autoplay; fullscreen" allowfullscreen></iframe>`
    : `<img src="${esc(it.full)}" alt="" onerror="this.outerHTML='<div class=&quot;falla&quot; style=&quot;position:static&quot;>No se pudo mostrar. ¿Está compartida como &quot;Cualquier persona con el enlace&quot;?</div>'">`;
  $('lb-pie').innerHTML = `<b>${esc(fechaLarga(it.fecha) || 'Sin fecha')}</b> · ${i + 1} de ${items.length}`;
  $('lb-ant').style.visibility = $('lb-sig').style.visibility = items.length > 1 ? 'visible' : 'hidden';
  if (TL && TL.id === sel) {                            // la barra temporal acompaña lo que se está viendo
    const g = TL.grupos.findIndex(gr => gr.items.some(x => x.i === i));
    if (g >= 0 && g !== TL.g) irA(g);
  }
}
function mover(n) { if (!LB) return; LB.i = (LB.i + n + LB.items.length) % LB.items.length; mostrar(); }
function cerrarLB() { $('lb').classList.remove('on'); $('lb-medio').innerHTML = ''; LB = null; }
$('lb-x').onclick = cerrarLB; $('lb-ant').onclick = () => mover(-1); $('lb-sig').onclick = () => mover(1);
$('lb').onclick = e => { if (e.target.id === 'lb') cerrarLB(); };
addEventListener('keydown', e => {
  if (!LB) return;
  if (e.key === 'Escape') cerrarLB(); if (e.key === 'ArrowLeft') mover(-1); if (e.key === 'ArrowRight') mover(1);
});

// ---------------------------------------------------------------- cabecera
// ---------------------------------------------------------------- filtros (estado y distrito)
// Cada desplegable sólo ofrece valores que tienen alguna obra (teniendo en cuenta el otro filtro).
const FIL = { estado: '', distrito: '' };
const pasa = (p, f = FIL) => (!f.estado || p.estado_ley === f.estado) && (!f.distrito || p.distrito.split(' / ').includes(f.distrito));
let VISIBLES = delGrupo(PEST);
const ORDEN_ESTADO = D.estados.map(e => e[0]);

function conteo(campo, filtro) {
  const m = new Map();
  for (const f of delGrupo(PEST)) {
    const p = f.properties, v = p[campo];
    if (v && pasa(p, filtro)) for (const x of campo === 'distrito' ? v.split(' / ') : [v]) m.set(x, (m.get(x) || 0) + 1);
  }
  return m;
}
function opciones() {
  const est = conteo('estado_ley', { estado: '', distrito: FIL.distrito });
  const dis = conteo('distrito', { estado: FIL.estado, distrito: '' });
  if (FIL.estado && !est.has(FIL.estado)) FIL.estado = '';
  if (FIL.distrito && !dis.has(FIL.distrito)) FIL.distrito = '';
  const ests = [...est.keys()].sort((a, b) => ORDEN_ESTADO.indexOf(a) - ORDEN_ESTADO.indexOf(b));
  const diss = [...dis.keys()].sort((a, b) => a.localeCompare(b, 'es'));
  $('f-estado').innerHTML = `<option value="">Estado: todos</option>` +
    ests.map(v => `<option value="${esc(v)}"${v === FIL.estado ? ' selected' : ''}>${esc(v)} (${est.get(v)})</option>`).join('');
  $('f-distrito').innerHTML = `<option value="">Distrito: todos</option>` +
    diss.map(v => `<option value="${esc(v)}"${v === FIL.distrito ? ' selected' : ''}>${esc(v)} (${dis.get(v)})</option>`).join('');
  $('f-estado').classList.toggle('activo', !!FIL.estado);
  $('f-distrito').classList.toggle('activo', !!FIL.distrito);
  $('f-limpiar').style.display = FIL.estado || FIL.distrito ? '' : 'none';
}
function filtroMapa() {
  if (!map.getLayer('o-base')) return;
  const f = ['in', ['get', 'id'], ['literal', VISIBLES.map(o => o.properties.id)]];
  for (const capa of ['o-halo', 'o-base', 'o-flujo', 'o-ext', 'o-hit']) if (map.getLayer(capa)) map.setFilter(capa, f);
  // red de contexto: sólo las rutas de la pestaña activa
  const rutas = [...new Set(delGrupo(PEST).flatMap(o => (D.tramos[o.properties.id] || []).map(t => t.ruta)))];
  if (map.getLayer('red')) map.setFilter('red', ['in', ['get', 'ruta'], ['literal', rutas]]);
}
function cabecera() {
  const total = delGrupo(PEST).length;
  const n = VISIBLES.length === total ? `${total} obras` : `${VISIBLES.length} de ${total} obras`;
  $('titulo').textContent = D.titulos[PEST];
  const hay = new Set(delGrupo(PEST).map(f => f.properties.estado_ley));
  $('leyenda').innerHTML = D.estados.filter(([a], k) => hay.has(a) || (PEST === 'priorizadas' && k < D.nFijos))
    .map(([a, c]) => `<span><i style="background:${c}"></i>${esc(a)}</span>`).join('');
  $('sub').textContent = n + kmTotal();
}
function filtrar() {
  vistaTocada = true;
  opciones();
  VISIBLES = delGrupo(PEST).filter(f => pasa(f.properties));
  filtroMapa();
  cabecera();
  elegir(null);                                       // vuelve a la lista con el resultado
  vistaInicial();
}
$('f-estado').onchange = e => { FIL.estado = e.target.value; filtrar(); };
$('f-distrito').onchange = e => { FIL.distrito = e.target.value; filtrar(); };
$('f-limpiar').onclick = () => { FIL.estado = ''; FIL.distrito = ''; filtrar(); };
// ---------------------------------------------------------------- pestañas
function marcarPest() {
  document.querySelectorAll('.pest').forEach(b => {
    b.classList.toggle('on', b.dataset.pest === PEST);
    b.setAttribute('aria-pressed', b.dataset.pest === PEST);
  });
}
document.querySelectorAll('.pest').forEach(b => b.onclick = () => {
  if (b.dataset.pest === PEST && sel == null) return;   // con una obra abierta, la pestaña vuelve a la lista
  if (b.dataset.pest !== PEST) { PEST = b.dataset.pest; FIL.estado = ''; FIL.distrito = ''; }
  marcarPest();
  $('cuerpo').scrollTop = 0;
  filtrar();
});
marcarPest();
opciones();

cabecera();

lista();
new ResizeObserver(() => map.resize()).observe(document.body);
</script></body></html>"""


def componente_visor(D, firma):
    """Escribe el HTML del visor con los datos (una vez por versión de datos) y declara el componente."""
    O = D['O']
    huella = hashlib.md5((repr(firma) + PLANTILLA + MAPA_OSCURO_URL + MAPA_CLARO_URL + MAPLIBRE_URL + FONDO_INICIAL + TITULO + TITULO_CONVENIOS +
                          O.drop(columns='geometry').to_json() + json.dumps(D['caminos'])).encode()).hexdigest()[:10]
    carpeta = os.path.join(tempfile.gettempdir(), f'visor_obras_{huella}')
    index = os.path.join(carpeta, 'index.html')
    if not os.path.exists(index):
        caja = O.total_bounds
        extremos = []
        for _, r in O.iterrows():
            for c in D['caminos'][int(r['id'])]:          # inicio y fin de cada tramo
                for xy in (c[:1] if len(c) == 1 else (c[0], c[-1])):      # una obra puntual tiene un solo punto
                    extremos.append({'type': 'Feature', 'properties': {'id': int(r['id']), 'color': r['color'], 'punto': int(len(c) == 1)},
                                     'geometry': {'type': 'Point', 'coordinates': xy}})
        props = [c for c in O.columns if c != 'geometry']
        datos = {
            'obras': json.loads(O[props + ['geometry']].to_json(drop_id=True)),
            'caminos': {str(k): v for k, v in D['caminos'].items()},     # id -> [coordenadas de cada tramo]
            'tramos': {str(k): v for k, v in D['tramos'].items()},       # id -> [ruta, tramo, sección, km de cada tramo]
            'extremos': {'type': 'FeatureCollection', 'features': extremos},
            'media': {str(i): D['docs'].get(i, []) for i in O['id']},
            'red': json.loads(D['red'].to_json(drop_id=True)) if D['red'] is not None else None,
            'prov': json.loads(D['prov'].to_json(drop_id=True)) if D['prov'] is not None else None,
            'estados': D['estados'], 'nFijos': ESTADOS_PRIORIZADAS,
            'limites': [[float(caja[0]), float(caja[1])], [float(caja[2]), float(caja[3])]], 'vistaInicial': VISTA_INICIAL,
            'mapaOscuroUrl': MAPA_OSCURO_URL, 'mapaClaroUrl': MAPA_CLARO_URL, 'fondoInicial': FONDO_INICIAL,
            'titulos': {'priorizadas': TITULO, 'convenios': TITULO_CONVENIOS},
        }
        os.makedirs(carpeta, exist_ok=True)
        tmp = index + '.tmp'
        html_txt = (PLANTILLA.replace('__MAPLIBRE__', MAPLIBRE_URL)
                    .replace('__DATOS__', json.dumps(datos, ensure_ascii=False, default=str)))
        with open(tmp, 'w', encoding='utf-8') as f:
            f.write(html_txt)
        os.replace(tmp, index)
    return components.declare_component(f'visor_obras_{huella}', path=carpeta)


# -----------------------------------------------------------------------------
# 5. Intro: video a pantalla completa; al terminar entra solo
# -----------------------------------------------------------------------------
JS_INTRO = """<script>
(function () {
  const doc = window.parent.document, PAUSA = __PAUSA_MS__, t0 = Date.now();
  let video = null, anterior = 0, listo = false, reintento = false;
  function entrar() {
    if (listo) return;
    listo = true;
    setTimeout(function pulsar() {
      const b = doc.querySelector('.st-key-btn_ingresar button');
      if (b) b.click(); else setTimeout(pulsar, 200);
    }, PAUSA);
  }
  function revisar() {
    const v = doc.querySelector('video');
    if (!v) { if (Date.now() - t0 > 10000) entrar(); return; }      // nunca apareció el video
    if (v !== video) {
      video = v; anterior = 0;
      v.addEventListener('ended', entrar);
      v.addEventListener('error', entrar);
    }
    if (v.error || v.ended) return entrar();
    if (v.duration && v.currentTime >= v.duration - 0.1) return entrar();
    if (v.loop && v.currentTime + 0.5 < anterior) return entrar();   // en bucle: terminó una vuelta
    anterior = v.currentTime;
    if (v.paused && v.currentTime === 0 && Date.now() - t0 > 4000) {  // autoplay bloqueado
      if (!reintento) { reintento = true; v.muted = true; v.play().catch(entrar); }
      else if (Date.now() - t0 > 8000) entrar();
    }
  }
  const id = setInterval(() => { revisar(); if (listo) clearInterval(id); }, 150);
  revisar();
})();
</script>"""


def pantalla_intro():
    st.markdown("""<style>
      [data-testid="stHeader"], [data-testid="stToolbar"], [data-testid="stDecoration"],
      [data-testid="stStatusWidget"], [data-testid="stSpinner"] { display: none !important; }
      .stApp, [data-testid="stMain"] { background: #000 !important; overflow: hidden !important; }
      .block-container { padding: 0 !important; }
      video.stVideo, [data-testid="stVideo"] {
          position: fixed !important; inset: 0; width: 100vw !important; height: 100vh !important;
          object-fit: cover; z-index: 0; pointer-events: none; background: #000; }
      video::-webkit-media-controls { display: none !important; }
      .st-key-btn_ingresar, .st-key-intro_js { position: fixed !important; width: 0 !important;
          height: 0 !important; overflow: hidden; opacity: 0; pointer-events: none; }
    </style>""", unsafe_allow_html=True)
    st.video(PATH_VIDEO, autoplay=True, muted=True, loop=False)
    # Botón invisible: lo pulsa el script cuando termina el video
    st.button('Ingresar', key='btn_ingresar', on_click=lambda: st.session_state.update(ingresado=True))
    with st.container(key='intro_js'):
        components.html(JS_INTRO.replace('__PAUSA_MS__', str(int(INTRO_PAUSA_S * 1000))), height=0)
    # Mientras se ve la intro, se trazan las obras (queda en caché)
    if PATH_BASE:
        try:
            procesar(PATH_SHP, PATH_BASE, PATH_PROVINCIAS, firma_archivos(PATH_SHP, PATH_BASE, PATH_PROVINCIAS))
        except Exception:  # noqa: BLE001  (el error se muestra al entrar)
            pass
    st.stop()


ss = st.session_state
if not ss.get('ingresado'):
    if PATH_VIDEO and os.path.exists(PATH_VIDEO):
        pantalla_intro()
    ss['ingresado'] = True

# -----------------------------------------------------------------------------
# 6. Visor a pantalla completa
# -----------------------------------------------------------------------------
st.markdown("""<style>
  [data-testid="stHeader"], [data-testid="stToolbar"], [data-testid="stDecoration"], [data-testid="stStatusWidget"],
  [data-testid="stSidebar"], [data-testid="stSidebarCollapsedControl"] { display: none !important; }
  .stApp, [data-testid="stAppViewContainer"], [data-testid="stMain"] { background: #05080d !important; overflow: hidden !important; }
  .block-container { padding: 0 !important; max-width: 100% !important; }
  .st-key-visor { position: fixed !important; inset: 0; z-index: 5; }
  .st-key-visor [data-testid="stElementContainer"], .st-key-visor iframe {
      position: fixed !important; inset: 0; width: 100vw !important; height: 100vh !important; border: 0; }
</style>""", unsafe_allow_html=True)

if not PATH_BASE:
    st.error('No encontré **obras_version_final.gpkg**. Ejecutá la celda 2 (Base de datos) '
             'y revisá que la base esté en:\n\n' + '\n'.join(f'- `{c}`' for c in CARPETAS_BASE))
    st.stop()

try:
    FIRMA = firma_archivos(PATH_SHP, PATH_BASE, PATH_PROVINCIAS)
    D = procesar(PATH_SHP, PATH_BASE, PATH_PROVINCIAS, FIRMA)
except Exception as e:  # noqa: BLE001
    import traceback
    traceback.print_exc()                       # detalle completo en ver_log()
    st.error(f'No se pudieron procesar los datos: {e}\n\nArchivos: base `{PATH_BASE}` · red vial `{PATH_SHP}` · '
             f'provincias `{PATH_PROVINCIAS}`. El detalle está en el log (celda ver_log()).')
    st.stop()

visor = componente_visor(D, FIRMA)
with st.container(key='visor'):
    visor(key='visor_obras', default=None)
