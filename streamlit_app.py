# =============================================================================
#  Visor "Obras priorizadas" · Red Vial Nacional — Streamlit
#
#  Intro:   VIDEO_OBRAS.mp4 a pantalla completa; al terminar entra solo.
#  Visor:   mapa MapLibre a pantalla completa. Cada obra se dibuja sobre la red vial (shp)
#           con movimiento: flujo animado sobre el tramo y un tren de obra de 3 máquinas
#           (fresadora, terminadora y rodillo) que recorre el tramo dejándolo "pavimentado".
#           Panel flotante: lista de obras y, al elegir una, sus datos, fotos y videos.
#
#  Datos:   obras_priorizadas.gpkg (lo genera generar_base_obras.ipynb).
#           Red vial, provincias y video en MyDrive/TRAMOS_PRIORIZADOS.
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
from shapely.geometry import LineString, Point
from shapely.ops import linemerge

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
                        f'{MYDRIVE}/OBRAS_PRIORIZADAS',
                        os.path.join(os.path.dirname(os.path.abspath(__file__)), 'datos')] if c]
# Opcional: nombres de distritos de la base de tramos de gestión, si está en Drive
PATH_DISTRITOS = f'{MYDRIVE}/SISTEMAS_GESTION/tramos_gestion.gpkg'


def buscar(nombre, patron=None):
    """Primer archivo llamado `nombre` (o que cumpla `patron`) en CARPETAS, hasta 2 niveles de subcarpetas."""
    for patron_i in [nombre] + ([patron] if patron else []):
        for c in CARPETAS:
            if not os.path.isdir(c):
                continue
            for nivel in ('', '*/', '*/*/'):
                hallados = sorted(glob.glob(os.path.join(c, nivel + patron_i)))
                if hallados:
                    return hallados[0]
    return None


PATH_BASE       = buscar('obras_priorizadas.gpkg')
PATH_SHP        = buscar('rutasjson_selLine.shp', '*.shp')
PATH_PROVINCIAS = buscar('provincias_ign.geojson')
PATH_VIDEO      = buscar('VIDEO_OBRAS.mp4', '*.mp4')
INTRO_PAUSA_S   = 0.6     # segundos en el último cuadro antes de entrar

# -----------------------------------------------------------------------------
# 2. Parámetros
# -----------------------------------------------------------------------------
SENTIDO = 'A'              # sentido de la red del shp que se usa para trazar
TITULO = 'OBRAS PRIORIZADAS · RED VIAL NACIONAL'

# Color de cada obra según la columna AREAS
COLORES_AREA = {
    'OBRAS': '#f59e0b',                          # ámbar
    'MANTENIMIENTO Y CONSERVACION': '#22d3ee',   # cian
}
OTROS_COLORES = ['#a3e635', '#f472b6', '#a78bfa', '#fb7185', '#34d399']

MAPA_OSCURO_URL = 'https://tiles.openfreemap.org/styles/dark'
MAPA_CLARO_URL = 'https://tiles.openfreemap.org/styles/positron'
MAPLIBRE_URL = 'https://unpkg.com/maplibre-gl@5/dist/maplibre-gl'
FONDO_INICIAL = 'satelite'          # 'satelite' · 'oscuro' · 'claro'

DIST_MAX_SNAP_M = 2000   # aviso si una coordenada queda a más de esto de la ruta
PUENTE_HUECOS_M = 300    # une cortes de la red de hasta esta distancia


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
    """9, 9.0, '0009', 'RN 9' -> '9'   |  '40A' -> '40A'  |  'A017' -> 'A017'."""
    if val is None or (isinstance(val, float) and np.isnan(val)):
        return ''
    if isinstance(val, (int, float, np.integer, np.floating)) and float(val).is_integer():
        return str(int(val))
    s = re.sub(r'[^A-Z0-9]', '', sin_tildes(val).upper())
    s = re.sub(r'^(RN|RUTA|R)(?=\d)', '', s)
    return s.lstrip('0') or '0'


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


def foto_urls(enlace, did):
    """Miniatura y versión grande de una foto (Drive: endpoint de miniaturas; si no, el enlace tal cual)."""
    did = did or drive_id(enlace)
    if did:
        base = f'https://drive.google.com/thumbnail?id={did}&sz='
        return dict(thumb=base + 'w480', full=base + 'w2000', link=enlace)
    return dict(thumb=enlace, full=enlace, link=enlace)


def video_urls(enlace, did):
    did = did or drive_id(enlace)
    if did:
        return dict(embed=f'https://drive.google.com/file/d/{did}/preview',
                    thumb=f'https://drive.google.com/thumbnail?id={did}&sz=w480', link=enlace)
    yt = youtube_id(enlace)
    if yt:
        return dict(embed=f'https://www.youtube.com/embed/{yt}?autoplay=1',
                    thumb=f'https://img.youtube.com/vi/{yt}/hqdefault.jpg', link=enlace)
    return dict(embed=enlace, thumb='', link=enlace)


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


def leer_sqlite(path, consultas):
    """Lee desde una copia local (SQLite sobre Google Drive puede fallar o bloquearse)."""
    tmp = os.path.join(tempfile.gettempdir(), 'visor_' + hashlib.md5(path.encode()).hexdigest()[:8] + '.gpkg')
    shutil.copyfile(path, tmp)
    with sqlite3.connect(f'file:{tmp}?mode=ro', uri=True) as con:
        return {k: pd.read_sql_query(q, con) for k, q in consultas.items()}


def nombres_distrito():
    if not os.path.exists(PATH_DISTRITOS):
        return {}
    try:
        d = leer_sqlite(PATH_DISTRITOS, {'d': 'SELECT distrito, nombre FROM distrito'})['d']
        return {int(k): reparar(v) for k, v in zip(d['distrito'], d['nombre'])}
    except Exception:  # noqa: BLE001  (es opcional)
        return {}


@st.cache_data(show_spinner='Trazando las obras sobre la red vial…')
def procesar(path_shp, path_base, path_prov, firma):
    log = []
    B = leer_sqlite(path_base, {
        'obra': 'SELECT * FROM obra ORDER BY id_obra',
        'foto': 'SELECT * FROM foto ORDER BY id_obra, id_foto',
        'video': 'SELECT * FROM video ORDER BY id_obra, id_video',
        'meta': 'SELECT clave, valor FROM metadatos',
    })
    meta = dict(zip(B['meta']['clave'], B['meta']['valor']))
    log.append(f"Base generada {meta.get('generado', '?')}: {meta.get('errores', '?')} errores y "
               f"{meta.get('avisos', '?')} avisos en el control de calidad")
    dist_nombre = nombres_distrito()

    # ---- Provincias (contornos) ----
    prov = None
    if path_prov and os.path.exists(path_prov):
        prov = gpd.read_file(path_prov).to_crs(4326)
        prov = prov.rename(columns={buscar_columna(prov, 'nombre'): 'nombre'})[['nombre', 'geometry']]
        prov['nombre'] = prov['nombre'].map(reparar)
        prov['geometry'] = prov.geometry.simplify(0.003, preserve_topology=True)
    else:
        log.append('⚠ No encontré provincias_ign.geojson: no se dibujan contornos.')

    # ---- SHP: sentido A ----
    red = None
    if path_shp and os.path.exists(path_shp):
        red = gpd.read_file(path_shp)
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

    # ---- Colores por área ----
    areas = []
    for a in B['obra']['area']:
        a = txt(a).strip()
        if a and a not in areas:
            areas.append(a)
    colores, extra = {}, iter(OTROS_COLORES * 5)
    for a in areas:
        colores[a] = COLORES_AREA.get(sin_tildes(a).upper(), None) or next(extra)

    # ---- Fotos y videos por obra ----
    fotos, videos = {}, {}
    for _, r in B['foto'].iterrows():
        fotos.setdefault(int(r['id_obra']), []).append(foto_urls(txt(r['enlace']), txt(r.get('drive_id'))))
    for _, r in B['video'].iterrows():
        videos.setdefault(int(r['id_obra']), []).append(video_urls(txt(r['enlace']), txt(r.get('drive_id'))))

    # ---- Obras ----
    filas = []
    for _, f in B['obra'].iterrows():
        f = f.copy()
        f['_ruta'] = norm_ruta(f['ruta'])
        i = int(f['id_obra'])
        etq = f'Obra {i} · RN {f["_ruta"]}'
        if any(vacio(f[c]) for c in ('lat_ini', 'lon_ini', 'lat_fin', 'lon_fin')):
            log.append(f'✗ {etq}: faltan coordenadas; no se dibuja.')
            continue
        geom, origen = trazar(f, etq)
        geom = solo_lineas(geom) or geom
        d = None if vacio(f['distrito']) else int(f['distrito'])
        area = txt(f['area']).strip()
        filas.append({
            'id': i, 'obra': txt(f['obra']), 'ruta': f['_ruta'], 'area': area,
            'color': colores.get(area, OTROS_COLORES[0]),
            'km': None if vacio(f['km']) else float(f['km']),
            'estado': txt(f['estado']), 'tramo': txt(f['tramo']), 'seccion': txt(f['seccion']),
            'distrito': d, 'distrito_nombre': dist_nombre.get(d, '') if d is not None else '',
            'id_sigo': None if vacio(f['id_sigo']) else int(f['id_sigo']),
            'fotos_act': txt(f['fotos_actualizadas']),
            'n_fotos': len(fotos.get(i, [])), 'n_videos': len(videos.get(i, [])),
            'trazado': origen, 'geometry': geom,
        })
    O = gpd.GeoDataFrame(filas, geometry='geometry', crs=4326)
    if O.empty:
        raise ValueError('Ninguna obra tiene coordenadas para dibujar.')
    log.append(f'Dibujadas {len(O)} de {len(B["obra"])} obras · {sum(map(len, fotos.values()))} fotos · '
               f'{sum(map(len, videos.values()))} videos')

    # Recorrido de cada obra (una sola línea continua, para el tren de máquinas)
    caminos = {}
    for _, r in O.iterrows():
        g = r.geometry
        partes = [g] if g.geom_type == 'LineString' else list(getattr(g, 'geoms', []))
        coords = []
        for p in partes:
            c = [list(map(lambda v: round(v, 6), xy[:2])) for xy in p.coords]
            if coords and c and np.hypot(c[0][0] - coords[-1][0], c[0][1] - coords[-1][1]) > \
                    np.hypot(c[-1][0] - coords[-1][0], c[-1][1] - coords[-1][1]):
                c = c[::-1]           # encadenar las piezas por su extremo más cercano
            coords += c
        caminos[int(r['id'])] = coords

    # Red de contexto: sólo las rutas de las obras
    contexto = None
    if red is not None:
        contexto = red[red['_ruta'].isin(set(O['ruta']))][['_ruta', 'geometry']].rename(columns={'_ruta': 'ruta'})
        contexto['geometry'] = contexto.geometry.simplify(0.0005)
        faltan = sorted(set(O['ruta']) - set(red['_ruta']))
        if faltan:
            log.append(f'⚠ Rutas de obras que no están en el shp: {faltan}')

    for linea in log:      # queda en el log de Streamlit (ver_log() en Colab)
        print('[visor]', linea, flush=True)
    return dict(O=O, caminos=caminos, fotos=fotos, videos=videos, red=contexto, prov=prov,
                colores=colores, meta=meta, log=log)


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
  #b-maq:not(.on) { opacity:.55; text-decoration:line-through; }
  .ctrl .sep { width:1px; background:var(--borde); margin:2px 3px; }

  /* Panel derecho */
  .panel { position:absolute; top:14px; right:14px; bottom:14px; width:var(--ancho-panel); z-index:3;
           display:flex; flex-direction:column; transition:transform .35s ease, opacity .35s ease; }
  body.sin-panel .panel { transform:translateX(calc(100% + 20px)); opacity:0; pointer-events:none; }
  .panel-cab { display:flex; align-items:center; gap:8px; padding:12px 14px 10px; border-bottom:1px solid var(--borde); }
  .panel-cab b { flex:1; font-size:15px; }
  .panel-cuerpo { flex:1; overflow-y:auto; padding:12px 14px 16px; }
  .panel-cuerpo::-webkit-scrollbar { width:8px; } .panel-cuerpo::-webkit-scrollbar-thumb { background:rgba(255,255,255,.18); border-radius:4px; }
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
  .tarjeta .t { font-weight:650; line-height:1.25; }
  .tarjeta .m { color:var(--tenue); font-size:12px; margin-top:3px; }
  .chip { display:inline-block; padding:1px 8px; border-radius:20px; font-size:11.5px; font-weight:700;
          background:rgba(255,255,255,.12); margin:0 4px 4px 0; }

  /* Detalle */
  .det-titulo { font-size:17px; font-weight:700; line-height:1.25; margin:2px 0 8px; }
  table.datos { border-collapse:collapse; width:100%; font-size:12.8px; margin:6px 0 4px; }
  table.datos td { padding:4px 0; border-bottom:1px solid rgba(255,255,255,.08); vertical-align:top; }
  table.datos td:first-child { color:var(--tenue); width:112px; font-size:11.5px; letter-spacing:.04em; text-transform:uppercase; padding-top:6px; }
  .pestanas { display:flex; gap:6px; margin:14px 0 10px; }
  .pestanas button { flex:1; }
  .pestanas button.on { background:rgba(255,255,255,.2); border-color:rgba(255,255,255,.35); }
  .galeria { display:grid; grid-template-columns:1fr 1fr; gap:7px; }
  .galeria .cel { position:relative; aspect-ratio:4/3; border-radius:9px; overflow:hidden; cursor:zoom-in;
                  background:#1b2433; border:1px solid var(--borde); }
  .galeria .cel:first-child:nth-last-child(odd) { grid-column:1 / -1; aspect-ratio:16/9; }
  .galeria img { width:100%; height:100%; object-fit:cover; display:block; transition:transform .3s; }
  .galeria .cel:hover img { transform:scale(1.06); }
  .galeria .play { position:absolute; inset:0; display:flex; align-items:center; justify-content:center; }
  .galeria .play b { width:46px; height:46px; border-radius:50%; background:rgba(0,0,0,.55); border:2px solid #fff;
                     display:flex; align-items:center; justify-content:center; font-size:18px; padding-left:3px; }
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
  .lb-pie { position:absolute; bottom:18px; left:0; right:0; text-align:center; color:var(--tenue); font-size:13px; }
  .lb-pie a { color:#9cc8ff; margin-left:10px; }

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
  <button id="b-maq" class="on" title="Mostrar u ocultar el tren de máquinas de la obra elegida">🚜 Máquinas</button>
  <button id="b-todo" title="Ver todas las obras">⤢ Todas</button>
</div>

<button class="btn abrir-panel vidrio" id="b-abrir">☰ Obras</button>
<div class="panel vidrio">
  <div class="panel-cab"><span id="volver"></span><b id="panel-tit">Obras</b>
    <button class="btn" id="b-cerrar" title="Ocultar el panel">✕</button></div>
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
let sel = null, fondo = D.fondoInicial, maquinas = true;   // maquinas: el tren se muestra en la obra elegida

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
const CAM = {};
for (const [id, c] of Object.entries(D.caminos)) {
  const cum = [0];
  for (let i = 1; i < c.length; i++) cum.push(cum[i - 1] + dist(c[i - 1], c[i]));
  CAM[id] = { c, cum, len: cum[cum.length - 1] || 0 };
}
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
const CENTROS = { type: 'FeatureCollection', features: Object.entries(CAM).filter(([, k]) => k.len).map(([id, k]) => (
  { type: 'Feature', properties: { id: +id, ruta: PORID[id].ruta }, geometry: { type: 'Point', coordinates: puntoEn(k, k.len / 2) } })) };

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

// ---------------------------------------------------------------- mapa
let map;
try {
  map = new maplibregl.Map({ container: 'map', style: ESTILOS[fondo], bounds: D.limites,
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
  return { top: 120, bottom: 70, left: 60, right: Math.min(derecha, innerWidth * 0.45) };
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
    paint: { 'line-color': '#ffffff', 'line-width': 2.6, 'line-opacity': 0.9, 'line-dasharray': SECUENCIA[0] } });
  // Tramo ya "pavimentado" por el tren: asfalto con el color de la obra y línea central
  map.addLayer({ id: 'av-borde', type: 'line', source: 'avance', layout: ronda,
    paint: { 'line-color': ['get', 'color'], 'line-width': 9 } });
  map.addLayer({ id: 'av-asfalto', type: 'line', source: 'avance', layout: ronda,
    paint: { 'line-color': '#1f2329', 'line-width': 5.5 } });
  map.addLayer({ id: 'av-centro', type: 'line', source: 'avance', layout: { 'line-cap': 'butt' },
    paint: { 'line-color': '#fde68a', 'line-width': 1.2, 'line-dasharray': [3, 3] } });
  map.addLayer({ id: 'o-ext', type: 'circle', source: 'extremos',
    paint: { 'circle-radius': 5.5, 'circle-color': ['get', 'color'], 'circle-stroke-color': '#fff', 'circle-stroke-width': 2 } });
  // Escudo de Ruta Nacional en el punto medio de cada obra (un punto por obra: con 'line-center'
  // MapLibre pone uno por cada mosaico que cruza la línea y salen repetidos)
  map.addSource('centros', { type: 'geojson', data: CENTROS });
  for (let n = 1; n <= 5; n++) if (!map.hasImage('escudo-' + n)) map.addImage('escudo-' + n, escudo(n), { pixelRatio: 2 });
  map.addLayer({ id: 'o-lbl', type: 'symbol', source: 'centros',
    layout: { 'icon-image': ['concat', 'escudo-', ['to-string', ['min', 5, ['length', ['get', 'ruta']]]]],
      'icon-anchor': 'bottom', 'icon-offset': [0, -14], 'icon-rotation-alignment': 'viewport',
      'text-field': ['get', 'ruta'], 'text-font': ['Noto Sans Bold'], 'text-size': 11, 'text-anchor': 'center',
      'text-offset': [0, -2.9], 'text-rotation-alignment': 'viewport', 'icon-allow-overlap': true, 'text-allow-overlap': true },
    paint: { 'text-color': '#111' } });
  // Capa invisible y ancha para que sea fácil pasar el mouse y hacer clic
  map.addLayer({ id: 'o-hit', type: 'line', source: 'obras', layout: ronda,
    paint: { 'line-color': '#000', 'line-width': 22, 'line-opacity': 0.001 } });
  resaltar();
  map.getSource('avance').setData(ultimoTrazo);      // al cambiar el fondo se conserva el tramo pavimentado
}

// Señal "Ruta Nacional": blanca, borde negro, pentágono invertido
function escudo(n) {
  const r = 2, w = Math.round((10 + 6.6 * n) * r), h = 27 * r, pico = h / 3;
  const c = document.createElement('canvas'); c.width = w; c.height = h;
  const g = c.getContext('2d');
  function forma(i) {
    const rd = Math.max(1, 3 * r - i), hombro = h - pico - i * 0.4, punta = h - i * 1.8;
    g.beginPath(); g.moveTo(i + rd, i); g.lineTo(w - i - rd, i); g.quadraticCurveTo(w - i, i, w - i, i + rd);
    g.lineTo(w - i, hombro); g.lineTo(w / 2, punta); g.lineTo(i, hombro); g.lineTo(i, i + rd);
    g.quadraticCurveTo(i, i, i + rd, i); g.closePath();
  }
  forma(0); g.fillStyle = '#111'; g.fill(); forma(1.6 * r); g.fillStyle = '#fff'; g.fill();
  return { width: w, height: h, data: new Uint8Array(g.getImageData(0, 0, w, h).data.buffer) };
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

// ---------------------------------------------------------------- tren de obra (requestAnimationFrame)
const TRENES = {};
function crearTrenes() {
  for (const id of Object.keys(CAM)) {
    TRENES[id] = TREN.map(tipo => {
      const el = document.createElement('div'); el.className = 'maq';
      el.innerHTML = `<div>${SVG[tipo]}</div>`;
      el.firstChild.style.opacity = 0;          // ocultas hasta que se elija la obra
      const mk = new maplibregl.Marker({ element: el, anchor: 'center' }).setLngLat(CAM[id].c[0]).addTo(map);
      return { el, inner: el.firstChild, mk };
    });
  }
}
crearTrenes();
let t0 = performance.now(), ultimoAvance = 0, paso = -1;
let tSel = 0, encendido = false;
const VACIO_FC = { type: 'FeatureCollection', features: [] };
let ultimoTrazo = VACIO_FC;
const tiempo = () => (performance.now() - t0) / 1000;
function apagarTrenes() {        // oculta las máquinas y el tramo pavimentado (el flujo sigue)
  for (const ms of Object.values(TRENES)) ms.forEach(m => { m.inner.style.opacity = 0; });
  ultimoTrazo = VACIO_FC;
  const s = map.getSource('avance'); if (s) s.setData(VACIO_FC);
  encendido = false;
}

function mPorPx(lat) { return 40075016.686 * Math.cos(lat * rad) / (512 * 2 ** map.getZoom()); }

function cuadro(ahora) {
  requestAnimationFrame(cuadro);
  if (!map.getLayer || !map.getLayer('o-flujo')) return;
  const t = (ahora - t0) / 1000;
  // 1) flujo luminoso sobre el vector de todas las obras (siempre)
  const p = Math.floor(t * 18) % SECUENCIA.length;
  if (p !== paso) { paso = p; map.setPaintProperty('o-flujo', 'line-dasharray', SECUENCIA[p]); }
  // 2) tren de máquinas y tramo pavimentado: sólo en la obra elegida y con "Máquinas" prendido
  if (sel == null || !CAM[sel] || !maquinas) { if (encendido) apagarTrenes(); return; }
  encendido = true;
  const k = Math.max(0.55, Math.min(1.15, 0.55 + (map.getZoom() - 4) * 0.11));
  const avance = [];
  for (const [id, cam] of [[String(sel), CAM[sel]]]) {      // sólo la obra elegida
    if (!cam.len) continue;
    const props = PORID[id];
    const ciclo = ((t - tSel) % (CICLO_S + PAUSA_S));          // el tren arranca desde el inicio al elegirla
    const f = Math.min(1, ciclo / CICLO_S);
    const medio = puntoEn(cam, cam.len / 2);
    const sepKm = SEPARACION_PX * k * mPorPx(medio[1]) / 1000;
    const completo = sepKm * 2.4 < cam.len * 0.8;           // si la obra se ve muy chica, sólo el rodillo
    const largo = completo ? cam.len + sepKm * 2 : cam.len;  // el tren entra y sale entero
    const dRod = f * largo - (completo ? sepKm * 2 : 0);
    const atenuar = ciclo > CICLO_S ? 0 : 1;                 // en la pausa final, se desvanecen
    TRENES[id].forEach((m, j) => {
      const d = dRod + (2 - j) * sepKm;                      // j=0 fresadora (adelante) … j=2 rodillo
      const dentro = d >= 0 && d <= cam.len && (completo || j === 2);
      m.el.style.setProperty('--k', k);
      m.inner.style.opacity = dentro ? atenuar : 0;
      if (!dentro) return;
      const pt = puntoEn(cam, d);
      const e = Math.max(cam.len * 0.002, sepKm * 0.15);
      const a = map.project(puntoEn(cam, d - e)), b = map.project(puntoEn(cam, d + e));
      let ang = Math.atan2(b.y - a.y, b.x - a.x) * 180 / Math.PI, voltear = 1;
      if (ang > 90 || ang < -90) { voltear = -1; ang = ang > 0 ? ang - 180 : ang + 180; }
      m.inner.style.transform = `rotate(${ang.toFixed(1)}deg) scaleX(${voltear})`;
      m.mk.setLngLat(pt);
    });
    if (dRod > 0) avance.push({ type: 'Feature', properties: { id: +id, color: props.color },
      geometry: { type: 'LineString', coordinates: hasta(cam, Math.min(dRod, cam.len)) } });
  }
  if (ahora - ultimoAvance > 60) {                           // la línea pavimentada, ~16 veces por segundo
    ultimoAvance = ahora;
    ultimoTrazo = { type: 'FeatureCollection', features: avance };
    const s = map.getSource('avance'); if (s) s.setData(ultimoTrazo);
  }
}
requestAnimationFrame(cuadro);

// Botón "Máquinas": oculta o muestra el tren (no frena nada; el flujo del vector sigue)
$('b-maq').onclick = () => {
  maquinas = !maquinas;
  $('b-maq').classList.toggle('on', maquinas);
  if (maquinas) tSel = tiempo();          // al volver a mostrarlas, el tren arranca desde el inicio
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
map.on('mousemove', 'o-hit', e => {
  const p = e.features[0].properties;
  marcar(p.id); map.getCanvas().style.cursor = 'pointer';
  tip.innerHTML = `<b>${esc(p.obra)}</b><br>RN ${esc(p.ruta)} · ${num(p.km)} km · ${esc(p.estado)}`;
  tip.style.left = (e.point.x + 14) + 'px'; tip.style.top = (e.point.y + 12) + 'px'; tip.style.display = 'block';
});
map.on('mouseleave', 'o-hit', () => { marcar(null); map.getCanvas().style.cursor = ''; tip.style.display = 'none'; });
map.on('click', 'o-hit', e => elegir(e.features[0].properties.id));

function caja(ids) {
  let c = null;
  for (const id of ids) for (const [x, y] of CAM[id]?.c || []) {
    if (!c) c = [x, y, x, y]; else { c[0] = Math.min(c[0], x); c[1] = Math.min(c[1], y); c[2] = Math.max(c[2], x); c[3] = Math.max(c[3], y); }
  }
  return c && [[c[0], c[1]], [c[2], c[3]]];
}
function encuadrar(ids, maxZoom) {
  const c = caja(ids); if (!c) return;
  map.fitBounds(c, { padding: pad(), maxZoom: maxZoom || 12, duration: 1400, essential: true });
}
$('b-todo').onclick = () => { elegir(null); encuadrar(Object.keys(CAM), 8); };

// ---------------------------------------------------------------- panel
function datoFila(k, v) { return v === '' || v == null ? '' : `<tr><td>${esc(k)}</td><td>${v}</td></tr>`; }

function lista() {
  $('volver').innerHTML = ''; $('panel-tit').textContent = 'Obras';
  const km = OBRAS.reduce((s, f) => s + (f.properties.km || 0), 0);
  let h = `<p class="resumen">${OBRAS.length} obras · ${num(km)} km · elegí una para ver el tren de obra, fotos y videos</p>`;
  for (const f of OBRAS) {
    const p = f.properties, foto = (D.media[p.id]?.fotos || [])[0];
    h += `<div class="tarjeta" data-id="${p.id}" style="--c:${p.color}">
      <div class="mini" style="${foto ? `background-image:url('${esc(foto.thumb)}')` : ''}">${foto ? '' : '🚧'}</div>
      <div><div class="t">${esc(p.obra)}</div>
        <div class="m">RN ${esc(p.ruta)} · ${num(p.km)} km · ${esc(p.estado)}</div>
        <div class="m">📷 ${p.n_fotos} · 🎬 ${p.n_videos}${p.fotos_act ? ' · ' + esc(p.fotos_act) : ''}</div></div></div>`;
  }
  $('cuerpo').innerHTML = h;
  document.querySelectorAll('.tarjeta').forEach(t => {
    const id = +t.dataset.id;
    t.onclick = () => elegir(id);
    t.onmouseenter = () => marcar(id); t.onmouseleave = () => marcar(null);
  });
}

let pestana = 'fotos';
function detalle(id) {
  const p = PORID[id], m = D.media[id] || { fotos: [], videos: [] };
  $('volver').innerHTML = '<button class="btn" id="b-volver" title="Volver a la lista">‹</button>';
  $('b-volver').onclick = () => { elegir(null); encuadrar(Object.keys(CAM), 8); };
  $('panel-tit').textContent = `Obra ${id}`;
  if (!m.fotos.length && m.videos.length) pestana = 'videos';
  const distrito = p.distrito == null ? '' : esc(p.distrito + (p.distrito_nombre ? ' · ' + p.distrito_nombre : ''));
  let h = `<div><span class="chip" style="background:${p.color};color:#111">${esc(p.area || 'Obra')}</span>
             <span class="chip">RN ${esc(p.ruta)}</span><span class="chip">${esc(p.estado)}</span></div>
    <div class="det-titulo">${esc(p.obra)}</div>
    <table class="datos">${datoFila('Tramo', esc(p.tramo))}${datoFila('Sección', esc(p.seccion))}
      ${datoFila('Longitud', p.km == null ? '' : num(p.km, 2) + ' km')}${datoFila('Distrito', distrito)}
      ${datoFila('ID SIGO', p.id_sigo == null ? '' : esc(p.id_sigo))}${datoFila('Fotos al', esc(p.fotos_act))}
      ${p.trazado === 'recta' ? datoFila('Trazado', 'línea recta (la ruta no está en la red)') : ''}</table>
    <div class="pestanas">
      <button class="btn ${pestana === 'fotos' ? 'on' : ''}" data-p="fotos">📷 Fotos (${m.fotos.length})</button>
      <button class="btn ${pestana === 'videos' ? 'on' : ''}" data-p="videos">🎬 Videos (${m.videos.length})</button></div>
    <div class="galeria" id="galeria"></div>`;
  $('cuerpo').innerHTML = h;
  document.querySelectorAll('.pestanas button').forEach(b => b.onclick = () => { pestana = b.dataset.p; detalle(id); });
  const items = m[pestana];
  const g = $('galeria');
  if (!items.length) { g.outerHTML = `<p class="vacio">Esta obra no tiene ${pestana} cargad${pestana === 'fotos' ? 'as' : 'os'}.</p>`; return; }
  g.innerHTML = items.map((it, i) => `<div class="cel" data-i="${i}">
      ${it.thumb ? `<img loading="lazy" src="${esc(it.thumb)}" alt="">` : ''}
      ${pestana === 'videos' ? '<div class="play"><b>▶</b></div>' : ''}</div>`).join('');
  g.querySelectorAll('.cel').forEach(c => {
    c.onclick = () => abrir(id, pestana, +c.dataset.i);
    const img = c.querySelector('img');
    if (img) img.onerror = () => { img.remove(); c.insertAdjacentHTML('afterbegin', `<div class="falla">No se pudo mostrar.<br>¿Está compartida como "Cualquier persona con el enlace"?<a href="${esc(items[+c.dataset.i].link)}" target="_blank" onclick="event.stopPropagation()">Abrir en Drive ↗</a></div>`); };
  });
}

function elegir(id) {
  if (id !== sel) { apagarTrenes(); tSel = tiempo(); }
  sel = id;
  resaltar();
  if (id == null) { lista(); return; }
  pestana = 'fotos';
  document.body.classList.remove('sin-panel');
  detalle(id);
  encuadrar([id], 11);
}
$('b-cerrar').onclick = () => { document.body.classList.add('sin-panel'); };
$('b-abrir').onclick = () => { document.body.classList.remove('sin-panel'); };

// ---------------------------------------------------------------- visor de fotos y videos
let LB = null;
function abrir(id, tipo, i) { LB = { items: (D.media[id] || {})[tipo] || [], tipo, i }; mostrar(); $('lb').classList.add('on'); }
function mostrar() {
  const { items, tipo, i } = LB, it = items[i];
  $('lb-medio').innerHTML = tipo === 'fotos'
    ? `<img src="${esc(it.full)}" alt="" onerror="this.outerHTML='<div class=&quot;falla&quot; style=&quot;position:static&quot;>No se pudo mostrar la foto. ¿Está compartida como &quot;Cualquier persona con el enlace&quot;?</div>'">`
    : `<iframe src="${esc(it.embed)}" allow="autoplay; fullscreen" allowfullscreen></iframe>`;
  $('lb-pie').innerHTML = `${tipo === 'fotos' ? 'Foto' : 'Video'} ${i + 1} de ${items.length}` +
    (it.link ? `<a href="${esc(it.link)}" target="_blank">Abrir en Drive ↗</a>` : '');
  $('lb-ant').style.visibility = $('lb-sig').style.visibility = items.length > 1 ? 'visible' : 'hidden';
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
$('titulo').textContent = D.titulo;
const kmTot = OBRAS.reduce((s, f) => s + (f.properties.km || 0), 0);
$('sub').textContent = `${OBRAS.length} obras · ${num(kmTot)} km`;
$('leyenda').innerHTML = D.areas.map(([a, c]) => `<span><i style="background:${c}"></i>${esc(a)}</span>`).join('');
lista();
new ResizeObserver(() => map.resize()).observe(document.body);
</script></body></html>"""


def componente_visor(D, firma):
    """Escribe el HTML del visor con los datos (una vez por versión de datos) y declara el componente."""
    O = D['O']
    huella = hashlib.md5((repr(firma) + PLANTILLA + MAPA_OSCURO_URL + MAPA_CLARO_URL + MAPLIBRE_URL + FONDO_INICIAL +
                          O.drop(columns='geometry').to_json() + json.dumps(D['caminos'])).encode()).hexdigest()[:10]
    carpeta = os.path.join(tempfile.gettempdir(), f'visor_obras_{huella}')
    index = os.path.join(carpeta, 'index.html')
    if not os.path.exists(index):
        caja = O.total_bounds
        extremos = []
        for _, r in O.iterrows():
            c = D['caminos'][int(r['id'])]
            for xy in (c[0], c[-1]):
                extremos.append({'type': 'Feature', 'properties': {'id': int(r['id']), 'color': r['color']},
                                 'geometry': {'type': 'Point', 'coordinates': xy}})
        props = [c for c in O.columns if c != 'geometry']
        datos = {
            'obras': json.loads(O[props + ['geometry']].to_json(drop_id=True)),
            'caminos': {str(k): v for k, v in D['caminos'].items()},
            'extremos': {'type': 'FeatureCollection', 'features': extremos},
            'media': {str(i): {'fotos': D['fotos'].get(i, []), 'videos': D['videos'].get(i, [])} for i in O['id']},
            'red': json.loads(D['red'].to_json(drop_id=True)) if D['red'] is not None else None,
            'prov': json.loads(D['prov'].to_json(drop_id=True)) if D['prov'] is not None else None,
            'areas': [[a, c] for a, c in D['colores'].items()],
            'limites': [[float(caja[0]), float(caja[1])], [float(caja[2]), float(caja[3])]],
            'mapaOscuroUrl': MAPA_OSCURO_URL, 'mapaClaroUrl': MAPA_CLARO_URL, 'fondoInicial': FONDO_INICIAL, 'titulo': TITULO,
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
    st.error('No encontré **obras_priorizadas.gpkg**. Ejecutá antes el notebook *generar_base_obras* '
             'y revisá que la base esté en alguna de estas carpetas:\n\n' + '\n'.join(f'- `{c}`' for c in CARPETAS))
    st.stop()

try:
    FIRMA = firma_archivos(PATH_SHP, PATH_BASE, PATH_PROVINCIAS)
    D = procesar(PATH_SHP, PATH_BASE, PATH_PROVINCIAS, FIRMA)
except Exception as e:  # noqa: BLE001
    st.error(f'No se pudieron procesar los datos: {e}')
    st.stop()

visor = componente_visor(D, FIRMA)
with st.container(key='visor'):
    visor(key='visor_obras', default=None)
