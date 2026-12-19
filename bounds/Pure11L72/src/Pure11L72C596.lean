import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229696 : CertTree := (.conflictDup 2 5 7 10)
theorem t229696_ok : checkTreeNode 11 72 17 [4,3,16,1,8,6,5,13,10,2] [] [] t229696 = true := by
  decide +kernel
def t229695 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229695_ok : checkTreeNode 11 72 17 [4,3,0,1,8,6,5,13,10,2] [16] [] t229695 = true := by
  decide +kernel
def t228215 : CertTree := (.branch false t229695 [(2,t229696)])
theorem t228215_ok : checkTreeNode 11 72 16 [4,3,0,1,8,6,5,13,10,2] [] [] t228215 = true := by
  dsimp only [t228215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229695_ok,t229696_ok]
  decide +kernel
def t228214 : CertTree := (.conflictDup 2 5 7 10)
theorem t228214_ok : checkTreeNode 11 72 16 [4,3,15,1,5,8,12,10,9,2] [] [] t228214 = true := by
  decide +kernel
def t228213 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228213_ok : checkTreeNode 11 72 16 [4,3,0,1,5,8,12,10,9,2] [15] [] t228213 = true := by
  decide +kernel
def t225237 : CertTree := (.advance 3 6 t228215)
theorem t225237_ok : checkTreeNode 11 72 15 [4,3,0,1,8,6,5,13,10,2] [] [] t225237 = true := by
  dsimp only [t225237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228215_ok]
  decide +kernel
def t225236 : CertTree := (.branch false t228213 [(2,t228214)])
theorem t225236_ok : checkTreeNode 11 72 15 [4,3,0,1,5,8,12,10,9,2] [] [] t225236 = true := by
  dsimp only [t225236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228213_ok,t228214_ok]
  decide +kernel
def t219010 : CertTree := (.conflictDup 5 7 7 10)
theorem t219010_ok : checkTreeNode 11 72 14 [4,3,0,1,8,13,5,6,10,2] [] [] t219010 = true := by
  decide +kernel
def t219009 : CertTree := (.conflictDup 1 3 7 9)
theorem t219009_ok : checkTreeNode 11 72 14 [4,3,13,1,8,0,5,6,10,2] [] [] t219009 = true := by
  decide +kernel
def t219008 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219008_ok : checkTreeNode 11 72 14 [4,3,0,1,8,0,5,6,10,2] [13] [] t219008 = true := by
  decide +kernel
def t219007 : CertTree := (.advance 4 6 t225237)
theorem t219007_ok : checkTreeNode 11 72 14 [4,3,0,1,8,6,5,13,10,2] [] [] t219007 = true := by
  dsimp only [t219007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225237_ok]
  decide +kernel
def t219006 : CertTree := (.conflictDup 2 4 4 6)
theorem t219006_ok : checkTreeNode 11 72 14 [4,3,13,1,8,6,5,0,10,2] [] [] t219006 = true := by
  decide +kernel
def t219005 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219005_ok : checkTreeNode 11 72 14 [4,3,0,1,8,6,5,0,10,2] [13] [] t219005 = true := by
  decide +kernel
def t219004 : CertTree := (.conflictDup 0 3 7 10)
theorem t219004_ok : checkTreeNode 11 72 14 [4,3,13,1,10,5,9,12,6,2] [] [] t219004 = true := by
  decide +kernel
def t219003 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t219003_ok : checkTreeNode 11 72 14 [4,3,0,1,10,5,9,12,6,2] [13] [] t219003 = true := by
  decide +kernel
def t219002 : CertTree := (.conflictDup 0 3 7 10)
theorem t219002_ok : checkTreeNode 11 72 14 [4,3,13,1,9,5,11,12,6,2] [] [] t219002 = true := by
  decide +kernel
def t219001 : CertTree := (.dual 13 [(1,p 0x3c618830c2)] [])
theorem t219001_ok : checkTreeNode 11 72 14 [4,3,0,1,9,5,11,12,6,2] [13] [] t219001 = true := by
  decide +kernel
def t219000 : CertTree := (.conflictDup 2 5 7 10)
theorem t219000_ok : checkTreeNode 11 72 14 [4,3,13,1,5,10,12,8,9,2] [] [] t219000 = true := by
  decide +kernel
def t218999 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218999_ok : checkTreeNode 11 72 14 [4,3,0,1,5,10,12,8,9,2] [13] [] t218999 = true := by
  decide +kernel
def t218998 : CertTree := (.advance 3 6 t225236)
theorem t218998_ok : checkTreeNode 11 72 14 [4,3,0,1,5,8,12,10,9,2] [] [] t218998 = true := by
  dsimp only [t218998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225236_ok]
  decide +kernel
def t205353 : CertTree := (.conflictDup 5 7 7 10)
theorem t205353_ok : checkTreeNode 11 72 13 [4,3,0,1,10,12,5,9,6,2] [] [] t205353 = true := by
  decide +kernel
def t205352 : CertTree := (.conflictDup 1 3 7 9)
theorem t205352_ok : checkTreeNode 11 72 13 [4,3,12,1,10,0,5,9,6,2] [] [] t205352 = true := by
  decide +kernel
def t205351 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205351_ok : checkTreeNode 11 72 13 [4,3,0,1,10,0,5,9,6,2] [12] [] t205351 = true := by
  decide +kernel
def t205350 : CertTree := (.conflictDup 3 6 7 10)
theorem t205350_ok : checkTreeNode 11 72 13 [4,3,0,1,10,9,5,12,6,2] [] [] t205350 = true := by
  decide +kernel
def t205349 : CertTree := (.conflictDup 0 3 4 6)
theorem t205349_ok : checkTreeNode 11 72 13 [4,3,12,1,10,9,5,0,6,2] [] [] t205349 = true := by
  decide +kernel
def t205348 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205348_ok : checkTreeNode 11 72 13 [4,3,0,1,10,9,5,0,6,2] [12] [] t205348 = true := by
  decide +kernel
def t205347 : CertTree := (.conflictDup 5 7 7 9)
theorem t205347_ok : checkTreeNode 11 72 13 [4,3,0,1,9,12,5,11,6,2] [] [] t205347 = true := by
  decide +kernel
def t205346 : CertTree := (.conflictDup 0 3 7 10)
theorem t205346_ok : checkTreeNode 11 72 13 [4,3,12,1,9,0,5,11,6,2] [] [] t205346 = true := by
  decide +kernel
def t205345 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205345_ok : checkTreeNode 11 72 13 [4,3,0,1,9,0,5,11,6,2] [12] [] t205345 = true := by
  decide +kernel
def t205344 : CertTree := (.conflictDup 4 6 7 10)
theorem t205344_ok : checkTreeNode 11 72 13 [4,3,0,1,9,11,5,12,6,2] [] [] t205344 = true := by
  decide +kernel
def t205343 : CertTree := (.conflictDup 1 4 5 7)
theorem t205343_ok : checkTreeNode 11 72 13 [4,3,12,1,9,11,5,0,6,2] [] [] t205343 = true := by
  decide +kernel
def t205342 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t205342_ok : checkTreeNode 11 72 13 [4,3,0,1,9,11,5,0,6,2] [12] [] t205342 = true := by
  decide +kernel
def t205341 : CertTree := (.branch false t219008 [(2,t219009),(5,t219010)])
theorem t205341_ok : checkTreeNode 11 72 13 [4,3,0,1,8,0,5,6,10,2] [] [] t205341 = true := by
  dsimp only [t205341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219008_ok,t219009_ok,t219010_ok]
  decide +kernel
def t205340 : CertTree := (.conflictDup 3 6 7 10)
theorem t205340_ok : checkTreeNode 11 72 13 [4,3,0,1,12,6,5,9,8,2] [] [] t205340 = true := by
  decide +kernel
def t205339 : CertTree := (.conflictDup 0 3 7 10)
theorem t205339_ok : checkTreeNode 11 72 13 [4,3,12,1,0,6,5,9,8,2] [] [] t205339 = true := by
  decide +kernel
def t205338 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205338_ok : checkTreeNode 11 72 13 [4,3,0,1,0,6,5,9,8,2] [12] [] t205338 = true := by
  decide +kernel
def t205337 : CertTree := (.branch false t219005 [(2,t219006),(7,t219007)])
theorem t205337_ok : checkTreeNode 11 72 13 [4,3,0,1,8,6,5,0,10,2] [] [] t205337 = true := by
  dsimp only [t205337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219005_ok,t219006_ok,t219007_ok]
  decide +kernel
def t205336 : CertTree := (.branch false t219003 [(2,t219004)])
theorem t205336_ok : checkTreeNode 11 72 13 [4,3,0,1,10,5,9,12,6,2] [] [] t205336 = true := by
  dsimp only [t205336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219003_ok,t219004_ok]
  decide +kernel
def t205335 : CertTree := (.conflictDup 1 3 4 6)
theorem t205335_ok : checkTreeNode 11 72 13 [4,3,12,1,10,5,9,0,6,2] [] [] t205335 = true := by
  decide +kernel
def t205334 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205334_ok : checkTreeNode 11 72 13 [4,3,0,1,10,5,9,0,6,2] [12] [] t205334 = true := by
  decide +kernel
def t205333 : CertTree := (.conflictDup 5 7 7 9)
theorem t205333_ok : checkTreeNode 11 72 13 [4,3,0,1,9,5,12,11,6,2] [] [] t205333 = true := by
  decide +kernel
def t205332 : CertTree := (.conflictDup 0 3 7 10)
theorem t205332_ok : checkTreeNode 11 72 13 [4,3,12,1,9,5,0,11,6,2] [] [] t205332 = true := by
  decide +kernel
def t205331 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t205331_ok : checkTreeNode 11 72 13 [4,3,0,1,9,5,0,11,6,2] [12] [] t205331 = true := by
  decide +kernel
def t205330 : CertTree := (.branch false t219001 [(2,t219002)])
theorem t205330_ok : checkTreeNode 11 72 13 [4,3,0,1,9,5,11,12,6,2] [] [] t205330 = true := by
  dsimp only [t205330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219001_ok,t219002_ok]
  decide +kernel
def t205329 : CertTree := (.conflictDup 1 4 5 7)
theorem t205329_ok : checkTreeNode 11 72 13 [4,3,12,1,9,5,11,0,6,2] [] [] t205329 = true := by
  decide +kernel
def t205328 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205328_ok : checkTreeNode 11 72 13 [4,3,0,1,9,5,11,0,6,2] [12] [] t205328 = true := by
  decide +kernel
def t205327 : CertTree := (.conflictDup 4 6 7 9)
theorem t205327_ok : checkTreeNode 11 72 13 [4,3,0,1,12,5,6,9,8,2] [] [] t205327 = true := by
  decide +kernel
def t205326 : CertTree := (.conflictDup 0 3 7 10)
theorem t205326_ok : checkTreeNode 11 72 13 [4,3,12,1,0,5,6,9,8,2] [] [] t205326 = true := by
  decide +kernel
def t205325 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205325_ok : checkTreeNode 11 72 13 [4,3,0,1,0,5,6,9,8,2] [12] [] t205325 = true := by
  decide +kernel
def t205324 : CertTree := (.conflictDup 4 6 7 9)
theorem t205324_ok : checkTreeNode 11 72 13 [4,3,0,1,5,12,11,9,8,2] [] [] t205324 = true := by
  decide +kernel
def t205323 : CertTree := (.conflictDup 0 3 7 10)
theorem t205323_ok : checkTreeNode 11 72 13 [4,3,12,1,5,0,11,9,8,2] [] [] t205323 = true := by
  decide +kernel
def t205322 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205322_ok : checkTreeNode 11 72 13 [4,3,0,1,5,0,11,9,8,2] [12] [] t205322 = true := by
  decide +kernel
def t205321 : CertTree := (.conflictDup 5 7 7 10)
theorem t205321_ok : checkTreeNode 11 72 13 [4,3,0,1,5,12,9,11,8,2] [] [] t205321 = true := by
  decide +kernel
def t205320 : CertTree := (.conflictDup 1 5 7 10)
theorem t205320_ok : checkTreeNode 11 72 13 [4,3,12,1,5,0,9,11,8,2] [] [] t205320 = true := by
  decide +kernel
def t205319 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205319_ok : checkTreeNode 11 72 13 [4,3,0,1,5,0,9,11,8,2] [12] [] t205319 = true := by
  decide +kernel
def t205318 : CertTree := (.conflictDup 5 7 7 9)
theorem t205318_ok : checkTreeNode 11 72 13 [4,3,0,1,5,11,9,12,8,2] [] [] t205318 = true := by
  decide +kernel
def t205317 : CertTree := (.conflictDup 0 4 5 7)
theorem t205317_ok : checkTreeNode 11 72 13 [4,3,12,1,5,11,9,0,8,2] [] [] t205317 = true := by
  decide +kernel
def t205316 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205316_ok : checkTreeNode 11 72 13 [4,3,0,1,5,11,9,0,8,2] [12] [] t205316 = true := by
  decide +kernel
def t205315 : CertTree := (.conflictDup 5 7 7 10)
theorem t205315_ok : checkTreeNode 11 72 13 [4,3,0,1,5,9,12,11,8,2] [] [] t205315 = true := by
  decide +kernel
def t205314 : CertTree := (.conflictDup 1 5 7 10)
theorem t205314_ok : checkTreeNode 11 72 13 [4,3,12,1,5,9,0,11,8,2] [] [] t205314 = true := by
  decide +kernel
def t205313 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t205313_ok : checkTreeNode 11 72 13 [4,3,0,1,5,9,0,11,8,2] [12] [] t205313 = true := by
  decide +kernel
def t205312 : CertTree := (.conflictDup 5 7 7 9)
theorem t205312_ok : checkTreeNode 11 72 13 [4,3,0,1,5,9,11,12,8,2] [] [] t205312 = true := by
  decide +kernel
def t205311 : CertTree := (.conflictDup 0 4 5 7)
theorem t205311_ok : checkTreeNode 11 72 13 [4,3,12,1,5,9,11,0,8,2] [] [] t205311 = true := by
  decide +kernel
def t205310 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205310_ok : checkTreeNode 11 72 13 [4,3,0,1,5,9,11,0,8,2] [12] [] t205310 = true := by
  decide +kernel
def t205309 : CertTree := (.conflictDup 4 6 7 9)
theorem t205309_ok : checkTreeNode 11 72 13 [4,3,0,1,5,12,10,8,9,2] [] [] t205309 = true := by
  decide +kernel
def t205308 : CertTree := (.conflictDup 0 3 7 10)
theorem t205308_ok : checkTreeNode 11 72 13 [4,3,12,1,5,0,10,8,9,2] [] [] t205308 = true := by
  decide +kernel
def t205307 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205307_ok : checkTreeNode 11 72 13 [4,3,0,1,5,0,10,8,9,2] [12] [] t205307 = true := by
  decide +kernel
def t205306 : CertTree := (.branch false t218999 [(2,t219000)])
theorem t205306_ok : checkTreeNode 11 72 13 [4,3,0,1,5,10,12,8,9,2] [] [] t205306 = true := by
  dsimp only [t205306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218999_ok,t219000_ok]
  decide +kernel
def t205305 : CertTree := (.conflictDup 0 3 7 10)
theorem t205305_ok : checkTreeNode 11 72 13 [4,3,12,1,5,10,0,8,9,2] [] [] t205305 = true := by
  decide +kernel
def t205304 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t205304_ok : checkTreeNode 11 72 13 [4,3,0,1,5,10,0,8,9,2] [12] [] t205304 = true := by
  decide +kernel
def t205303 : CertTree := (.conflictDup 3 6 6 8)
theorem t205303_ok : checkTreeNode 11 72 13 [4,3,0,1,5,12,8,10,9,2] [] [] t205303 = true := by
  decide +kernel
def t205302 : CertTree := (.conflictDup 1 5 7 10)
theorem t205302_ok : checkTreeNode 11 72 13 [4,3,12,1,5,0,8,10,9,2] [] [] t205302 = true := by
  decide +kernel
def t205301 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205301_ok : checkTreeNode 11 72 13 [4,3,0,1,5,0,8,10,9,2] [12] [] t205301 = true := by
  decide +kernel
def t205300 : CertTree := (.conflictDup 4 7 7 10)
theorem t205300_ok : checkTreeNode 11 72 13 [4,3,0,1,5,10,8,12,9,2] [] [] t205300 = true := by
  decide +kernel
def t205299 : CertTree := (.conflictDup 2 5 5 7)
theorem t205299_ok : checkTreeNode 11 72 13 [4,3,12,1,5,10,8,0,9,2] [] [] t205299 = true := by
  decide +kernel
def t205298 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205298_ok : checkTreeNode 11 72 13 [4,3,0,1,5,10,8,0,9,2] [12] [] t205298 = true := by
  decide +kernel
def t205297 : CertTree := (.conflictDup 2 4 8 10)
theorem t205297_ok : checkTreeNode 11 72 13 [4,3,12,1,5,10,8,9,11,2] [] [] t205297 = true := by
  decide +kernel
def t205296 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t205296_ok : checkTreeNode 11 72 13 [4,3,0,1,5,10,8,9,11,2] [12] [] t205296 = true := by
  decide +kernel
def t205295 : CertTree := (.advance 4 6 t218998)
theorem t205295_ok : checkTreeNode 11 72 13 [4,3,0,1,5,8,12,10,9,2] [] [] t205295 = true := by
  dsimp only [t205295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218998_ok]
  decide +kernel
def t205294 : CertTree := (.conflictDup 1 5 7 10)
theorem t205294_ok : checkTreeNode 11 72 13 [4,3,12,1,5,8,0,10,9,2] [] [] t205294 = true := by
  decide +kernel
def t205293 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t205293_ok : checkTreeNode 11 72 13 [4,3,0,1,5,8,0,10,9,2] [12] [] t205293 = true := by
  decide +kernel
def t205292 : CertTree := (.conflictDup 4 7 7 10)
theorem t205292_ok : checkTreeNode 11 72 13 [4,3,0,1,5,8,10,12,9,2] [] [] t205292 = true := by
  decide +kernel
def t205291 : CertTree := (.conflictDup 2 5 5 7)
theorem t205291_ok : checkTreeNode 11 72 13 [4,3,12,1,5,8,10,0,9,2] [] [] t205291 = true := by
  decide +kernel
def t205290 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205290_ok : checkTreeNode 11 72 13 [4,3,0,1,5,8,10,0,9,2] [12] [] t205290 = true := by
  decide +kernel
def t180357 : CertTree := (.branch false t205351 [(2,t205352),(5,t205353)])
theorem t180357_ok : checkTreeNode 11 72 12 [4,3,0,1,10,0,5,9,6,2] [] [] t180357 = true := by
  dsimp only [t180357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205351_ok,t205352_ok,t205353_ok]
  decide +kernel
def t180356 : CertTree := (.conflictDup 3 6 6 9)
theorem t180356_ok : checkTreeNode 11 72 12 [4,3,0,1,11,9,5,10,6,2] [] [] t180356 = true := by
  decide +kernel
def t180355 : CertTree := (.conflictDup 0 3 7 10)
theorem t180355_ok : checkTreeNode 11 72 12 [4,3,11,1,0,9,5,10,6,2] [] [] t180355 = true := by
  decide +kernel
def t180354 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t180354_ok : checkTreeNode 11 72 12 [4,3,0,1,0,9,5,10,6,2] [11] [] t180354 = true := by
  decide +kernel
def t180353 : CertTree := (.branch false t205348 [(2,t205349),(7,t205350)])
theorem t180353_ok : checkTreeNode 11 72 12 [4,3,0,1,10,9,5,0,6,2] [] [] t180353 = true := by
  dsimp only [t180353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205348_ok,t205349_ok,t205350_ok]
  decide +kernel
def t180352 : CertTree := (.branch false t205345 [(2,t205346),(5,t205347)])
theorem t180352_ok : checkTreeNode 11 72 12 [4,3,0,1,9,0,5,11,6,2] [] [] t180352 = true := by
  dsimp only [t180352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205345_ok,t205346_ok,t205347_ok]
  decide +kernel
def t180351 : CertTree := (.branch false t205342 [(2,t205343),(7,t205344)])
theorem t180351_ok : checkTreeNode 11 72 12 [4,3,0,1,9,11,5,0,6,2] [] [] t180351 = true := by
  dsimp only [t180351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205342_ok,t205343_ok,t205344_ok]
  decide +kernel
def t180350 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t180350_ok : checkTreeNode 11 72 12 [4,3,11,1,9,0,5,0,6,2] [] [] t180350 = true := by
  decide +kernel
def t180349 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180349_ok : checkTreeNode 11 72 12 [4,3,0,1,9,0,5,0,6,2] [11] [] t180349 = true := by
  decide +kernel
def t180348 : CertTree := (.advance 8 10 t205341)
theorem t180348_ok : checkTreeNode 11 72 12 [4,3,0,1,8,0,5,6,10,2] [] [] t180348 = true := by
  dsimp only [t180348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205341_ok]
  decide +kernel
def t180347 : CertTree := (.branch false t205338 [(2,t205339),(4,t205340)])
theorem t180347_ok : checkTreeNode 11 72 12 [4,3,0,1,0,6,5,9,8,2] [] [] t180347 = true := by
  dsimp only [t180347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205338_ok,t205339_ok,t205340_ok]
  decide +kernel
def t180346 : CertTree := (.advance 8 10 t205337)
theorem t180346_ok : checkTreeNode 11 72 12 [4,3,0,1,8,6,5,0,10,2] [] [] t180346 = true := by
  dsimp only [t180346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205337_ok]
  decide +kernel
def t180345 : CertTree := (.conflictDup 4 6 7 9)
theorem t180345_ok : checkTreeNode 11 72 12 [4,3,0,1,11,5,9,10,6,2] [] [] t180345 = true := by
  decide +kernel
def t180344 : CertTree := (.conflictDup 0 3 7 10)
theorem t180344_ok : checkTreeNode 11 72 12 [4,3,11,1,0,5,9,10,6,2] [] [] t180344 = true := by
  decide +kernel
def t180343 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t180343_ok : checkTreeNode 11 72 12 [4,3,0,1,0,5,9,10,6,2] [11] [] t180343 = true := by
  decide +kernel
def t180342 : CertTree := (.branch false t205334 [(2,t205335),(7,t205336)])
theorem t180342_ok : checkTreeNode 11 72 12 [4,3,0,1,10,5,9,0,6,2] [] [] t180342 = true := by
  dsimp only [t180342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205334_ok,t205335_ok,t205336_ok]
  decide +kernel
def t180341 : CertTree := (.branch false t205331 [(2,t205332),(6,t205333)])
theorem t180341_ok : checkTreeNode 11 72 12 [4,3,0,1,9,5,0,11,6,2] [] [] t180341 = true := by
  dsimp only [t180341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205331_ok,t205332_ok,t205333_ok]
  decide +kernel
def t180340 : CertTree := (.branch false t205328 [(2,t205329),(7,t205330)])
theorem t180340_ok : checkTreeNode 11 72 12 [4,3,0,1,9,5,11,0,6,2] [] [] t180340 = true := by
  dsimp only [t180340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205328_ok,t205329_ok,t205330_ok]
  decide +kernel
def t180339 : CertTree := (.conflictDup 1 3 4 6)
theorem t180339_ok : checkTreeNode 11 72 12 [4,3,11,1,9,5,0,0,6,2] [] [] t180339 = true := by
  decide +kernel
def t180338 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t180338_ok : checkTreeNode 11 72 12 [4,3,0,1,9,5,0,0,6,2] [11] [] t180338 = true := by
  decide +kernel
def t180337 : CertTree := (.conflictDup 5 7 7 9)
theorem t180337_ok : checkTreeNode 11 72 12 [4,3,0,1,8,5,11,6,10,2] [] [] t180337 = true := by
  decide +kernel
def t180336 : CertTree := (.conflictDup 2 4 8 10)
theorem t180336_ok : checkTreeNode 11 72 12 [4,3,11,1,8,5,0,6,10,2] [] [] t180336 = true := by
  decide +kernel
def t180335 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t180335_ok : checkTreeNode 11 72 12 [4,3,0,1,8,5,0,6,10,2] [11] [] t180335 = true := by
  decide +kernel
def t180334 : CertTree := (.conflictDup 4 6 8 10)
theorem t180334_ok : checkTreeNode 11 72 12 [4,3,0,1,8,5,10,6,11,2] [] [] t180334 = true := by
  decide +kernel
def t180333 : CertTree := (.conflictDup 1 4 5 7)
theorem t180333_ok : checkTreeNode 11 72 12 [4,3,11,1,8,5,10,6,0,2] [] [] t180333 = true := by
  decide +kernel
def t180332 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t180332_ok : checkTreeNode 11 72 12 [4,3,0,1,8,5,10,6,0,2] [11] [] t180332 = true := by
  decide +kernel
def t180331 : CertTree := (.branch false t205325 [(2,t205326),(4,t205327)])
theorem t180331_ok : checkTreeNode 11 72 12 [4,3,0,1,0,5,6,9,8,2] [] [] t180331 = true := by
  dsimp only [t180331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205325_ok,t205326_ok,t205327_ok]
  decide +kernel
def t180330 : CertTree := (.branch false t205322 [(2,t205323),(5,t205324)])
theorem t180330_ok : checkTreeNode 11 72 12 [4,3,0,1,5,0,11,9,8,2] [] [] t180330 = true := by
  dsimp only [t180330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205322_ok,t205323_ok,t205324_ok]
  decide +kernel
def t180329 : CertTree := (.conflictDup 3 6 7 9)
theorem t180329_ok : checkTreeNode 11 72 12 [4,3,0,1,5,11,0,9,8,2] [] [] t180329 = true := by
  decide +kernel
def t180328 : CertTree := (.conflictDup 0 4 7 10)
theorem t180328_ok : checkTreeNode 11 72 12 [4,3,11,1,5,0,0,9,8,2] [] [] t180328 = true := by
  decide +kernel
def t180327 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t180327_ok : checkTreeNode 11 72 12 [4,3,0,1,5,0,0,9,8,2] [11] [] t180327 = true := by
  decide +kernel
def t180326 : CertTree := (.branch false t205319 [(2,t205320),(5,t205321)])
theorem t180326_ok : checkTreeNode 11 72 12 [4,3,0,1,5,0,9,11,8,2] [] [] t180326 = true := by
  dsimp only [t180326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205319_ok,t205320_ok,t205321_ok]
  decide +kernel
def t180325 : CertTree := (.branch false t205316 [(2,t205317),(7,t205318)])
theorem t180325_ok : checkTreeNode 11 72 12 [4,3,0,1,5,11,9,0,8,2] [] [] t180325 = true := by
  dsimp only [t180325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205316_ok,t205317_ok,t205318_ok]
  decide +kernel
def t180324 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t180324_ok : checkTreeNode 11 72 12 [4,3,11,1,5,0,9,0,8,2] [] [] t180324 = true := by
  decide +kernel
def t180323 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180323_ok : checkTreeNode 11 72 12 [4,3,0,1,5,0,9,0,8,2] [11] [] t180323 = true := by
  decide +kernel
def t180322 : CertTree := (.branch false t205313 [(2,t205314),(6,t205315)])
theorem t180322_ok : checkTreeNode 11 72 12 [4,3,0,1,5,9,0,11,8,2] [] [] t180322 = true := by
  dsimp only [t180322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205313_ok,t205314_ok,t205315_ok]
  decide +kernel
def t180321 : CertTree := (.branch false t205310 [(2,t205311),(7,t205312)])
theorem t180321_ok : checkTreeNode 11 72 12 [4,3,0,1,5,9,11,0,8,2] [] [] t180321 = true := by
  dsimp only [t180321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205310_ok,t205311_ok,t205312_ok]
  decide +kernel
def t180320 : CertTree := (.conflictDup 1 3 4 6)
theorem t180320_ok : checkTreeNode 11 72 12 [4,3,11,1,5,9,0,0,8,2] [] [] t180320 = true := by
  decide +kernel
def t180319 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t180319_ok : checkTreeNode 11 72 12 [4,3,0,1,5,9,0,0,8,2] [11] [] t180319 = true := by
  decide +kernel
def t180318 : CertTree := (.branch false t205307 [(2,t205308),(5,t205309)])
theorem t180318_ok : checkTreeNode 11 72 12 [4,3,0,1,5,0,10,8,9,2] [] [] t180318 = true := by
  dsimp only [t180318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205307_ok,t205308_ok,t205309_ok]
  decide +kernel
def t180317 : CertTree := (.branch false t205304 [(2,t205305),(6,t205306)])
theorem t180317_ok : checkTreeNode 11 72 12 [4,3,0,1,5,10,0,8,9,2] [] [] t180317 = true := by
  dsimp only [t180317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205304_ok,t205305_ok,t205306_ok]
  decide +kernel
def t180316 : CertTree := (.conflictDup 5 7 7 10)
theorem t180316_ok : checkTreeNode 11 72 12 [4,3,0,1,5,11,9,8,10,2] [] [] t180316 = true := by
  decide +kernel
def t180315 : CertTree := (.conflictDup 2 4 8 10)
theorem t180315_ok : checkTreeNode 11 72 12 [4,3,11,1,5,0,9,8,10,2] [] [] t180315 = true := by
  decide +kernel
def t180314 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180314_ok : checkTreeNode 11 72 12 [4,3,0,1,5,0,9,8,10,2] [11] [] t180314 = true := by
  decide +kernel
def t180313 : CertTree := (.conflictDup 5 7 7 9)
theorem t180313_ok : checkTreeNode 11 72 12 [4,3,0,1,5,10,9,8,11,2] [] [] t180313 = true := by
  decide +kernel
def t180312 : CertTree := (.conflictDup 2 5 6 8)
theorem t180312_ok : checkTreeNode 11 72 12 [4,3,11,1,5,10,9,8,0,2] [] [] t180312 = true := by
  decide +kernel
def t180311 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t180311_ok : checkTreeNode 11 72 12 [4,3,0,1,5,10,9,8,0,2] [11] [] t180311 = true := by
  decide +kernel
def t180310 : CertTree := (.conflictDup 5 7 7 10)
theorem t180310_ok : checkTreeNode 11 72 12 [4,3,0,1,5,9,11,8,10,2] [] [] t180310 = true := by
  decide +kernel
def t180309 : CertTree := (.conflictDup 2 4 8 10)
theorem t180309_ok : checkTreeNode 11 72 12 [4,3,11,1,5,9,0,8,10,2] [] [] t180309 = true := by
  decide +kernel
def t180308 : CertTree := (.dual 4 [(1,p 0x1ce71220c4),(3,p 0x39ce)] [])
theorem t180308_ok : checkTreeNode 11 72 12 [4,3,0,1,5,9,0,8,10,2] [11] [] t180308 = true := by
  decide +kernel
def t180307 : CertTree := (.conflictDup 5 7 7 9)
theorem t180307_ok : checkTreeNode 11 72 12 [4,3,0,1,5,9,10,8,11,2] [] [] t180307 = true := by
  decide +kernel
def t180306 : CertTree := (.conflictDup 0 3 6 8)
theorem t180306_ok : checkTreeNode 11 72 12 [4,3,11,1,5,9,10,8,0,2] [] [] t180306 = true := by
  decide +kernel
def t180305 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t180305_ok : checkTreeNode 11 72 12 [4,3,0,1,5,9,10,8,0,2] [11] [] t180305 = true := by
  decide +kernel
def t180304 : CertTree := (.branch false t205301 [(2,t205302),(5,t205303)])
theorem t180304_ok : checkTreeNode 11 72 12 [4,3,0,1,5,0,8,10,9,2] [] [] t180304 = true := by
  dsimp only [t180304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205301_ok,t205302_ok,t205303_ok]
  decide +kernel
def t180303 : CertTree := (.branch false t205298 [(2,t205299),(7,t205300)])
theorem t180303_ok : checkTreeNode 11 72 12 [4,3,0,1,5,10,8,0,9,2] [] [] t180303 = true := by
  dsimp only [t180303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205298_ok,t205299_ok,t205300_ok]
  decide +kernel
def t180302 : CertTree := (.conflictDup 5 7 7 9)
theorem t180302_ok : checkTreeNode 11 72 12 [4,3,0,1,5,11,8,9,10,2] [] [] t180302 = true := by
  decide +kernel
def t180301 : CertTree := (.conflictDup 2 4 8 10)
theorem t180301_ok : checkTreeNode 11 72 12 [4,3,11,1,5,0,8,9,10,2] [] [] t180301 = true := by
  decide +kernel
def t180300 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180300_ok : checkTreeNode 11 72 12 [4,3,0,1,5,0,8,9,10,2] [11] [] t180300 = true := by
  decide +kernel
def t180299 : CertTree := (.branch false t205296 [(2,t205297)])
theorem t180299_ok : checkTreeNode 11 72 12 [4,3,0,1,5,10,8,9,11,2] [] [] t180299 = true := by
  dsimp only [t180299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205296_ok,t205297_ok]
  decide +kernel
def t180298 : CertTree := (.conflictDup 2 5 6 8)
theorem t180298_ok : checkTreeNode 11 72 12 [4,3,11,1,5,10,8,9,0,2] [] [] t180298 = true := by
  decide +kernel
def t180297 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t180297_ok : checkTreeNode 11 72 12 [4,3,0,1,5,10,8,9,0,2] [11] [] t180297 = true := by
  decide +kernel
def t180296 : CertTree := (.conflictDup 3 7 7 10)
theorem t180296_ok : checkTreeNode 11 72 12 [4,3,0,1,5,9,8,11,10,2] [] [] t180296 = true := by
  decide +kernel
def t180295 : CertTree := (.conflictDup 2 4 8 10)
theorem t180295_ok : checkTreeNode 11 72 12 [4,3,11,1,5,9,8,0,10,2] [] [] t180295 = true := by
  decide +kernel
def t180294 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180294_ok : checkTreeNode 11 72 12 [4,3,0,1,5,9,8,0,10,2] [11] [] t180294 = true := by
  decide +kernel
def t180293 : CertTree := (.conflictDup 3 7 7 10)
theorem t180293_ok : checkTreeNode 11 72 12 [4,3,0,1,5,9,8,10,11,2] [] [] t180293 = true := by
  decide +kernel
def t180292 : CertTree := (.conflictDup 0 3 6 8)
theorem t180292_ok : checkTreeNode 11 72 12 [4,3,11,1,5,9,8,10,0,2] [] [] t180292 = true := by
  decide +kernel
def t180291 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t180291_ok : checkTreeNode 11 72 12 [4,3,0,1,5,9,8,10,0,2] [11] [] t180291 = true := by
  decide +kernel
def t180290 : CertTree := (.branch false t205293 [(2,t205294),(6,t205295)])
theorem t180290_ok : checkTreeNode 11 72 12 [4,3,0,1,5,8,0,10,9,2] [] [] t180290 = true := by
  dsimp only [t180290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205293_ok,t205294_ok,t205295_ok]
  decide +kernel
def t180289 : CertTree := (.branch false t205290 [(2,t205291),(7,t205292)])
theorem t180289_ok : checkTreeNode 11 72 12 [4,3,0,1,5,8,10,0,9,2] [] [] t180289 = true := by
  dsimp only [t180289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205290_ok,t205291_ok,t205292_ok]
  decide +kernel
def t180288 : CertTree := (.conflictDup 5 7 7 9)
theorem t180288_ok : checkTreeNode 11 72 12 [4,3,0,1,5,8,11,9,10,2] [] [] t180288 = true := by
  decide +kernel
def t180287 : CertTree := (.conflictDup 2 4 8 10)
theorem t180287_ok : checkTreeNode 11 72 12 [4,3,11,1,5,8,0,9,10,2] [] [] t180287 = true := by
  decide +kernel
def t180286 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t180286_ok : checkTreeNode 11 72 12 [4,3,0,1,5,8,0,9,10,2] [11] [] t180286 = true := by
  decide +kernel
def t180285 : CertTree := (.conflictDup 4 6 8 10)
theorem t180285_ok : checkTreeNode 11 72 12 [4,3,0,1,5,8,10,9,11,2] [] [] t180285 = true := by
  decide +kernel
def t180284 : CertTree := (.conflictDup 0 4 6 8)
theorem t180284_ok : checkTreeNode 11 72 12 [4,3,11,1,5,8,10,9,0,2] [] [] t180284 = true := by
  decide +kernel
def t180283 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t180283_ok : checkTreeNode 11 72 12 [4,3,0,1,5,8,10,9,0,2] [11] [] t180283 = true := by
  decide +kernel
def t180282 : CertTree := (.conflictDup 3 7 7 10)
theorem t180282_ok : checkTreeNode 11 72 12 [4,3,0,1,5,8,9,11,10,2] [] [] t180282 = true := by
  decide +kernel
def t180281 : CertTree := (.conflictDup 2 4 8 10)
theorem t180281_ok : checkTreeNode 11 72 12 [4,3,11,1,5,8,9,0,10,2] [] [] t180281 = true := by
  decide +kernel
def t180280 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180280_ok : checkTreeNode 11 72 12 [4,3,0,1,5,8,9,0,10,2] [11] [] t180280 = true := by
  decide +kernel
def t146665 : CertTree := (.conflictDup 5 7 7 9)
theorem t146665_ok : checkTreeNode 11 72 11 [4,3,0,1,0,10,5,9,6,2] [] [] t146665 = true := by
  decide +kernel
def t146664 : CertTree := (.advance 3 5 t180357)
theorem t146664_ok : checkTreeNode 11 72 11 [4,3,0,1,10,0,5,9,6,2] [] [] t146664 = true := by
  dsimp only [t146664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180357_ok]
  decide +kernel
def t146663 : CertTree := (.conflictDup 0 3 7 10)
theorem t146663_ok : checkTreeNode 11 72 11 [4,3,10,1,0,0,5,9,6,2] [] [] t146663 = true := by
  decide +kernel
def t146662 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t146662_ok : checkTreeNode 11 72 11 [4,3,0,1,0,0,5,9,6,2] [10] [] t146662 = true := by
  decide +kernel
def t146661 : CertTree := (.branch false t180354 [(2,t180355),(4,t180356)])
theorem t146661_ok : checkTreeNode 11 72 11 [4,3,0,1,0,9,5,10,6,2] [] [] t146661 = true := by
  dsimp only [t146661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180354_ok,t180355_ok,t180356_ok]
  decide +kernel
def t146660 : CertTree := (.advance 3 5 t180353)
theorem t146660_ok : checkTreeNode 11 72 11 [4,3,0,1,10,9,5,0,6,2] [] [] t146660 = true := by
  dsimp only [t146660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180353_ok]
  decide +kernel
def t146659 : CertTree := (.conflictDup 1 4 5 7)
theorem t146659_ok : checkTreeNode 11 72 11 [4,3,10,1,0,9,5,0,6,2] [] [] t146659 = true := by
  decide +kernel
def t146658 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t146658_ok : checkTreeNode 11 72 11 [4,3,0,1,0,9,5,0,6,2] [10] [] t146658 = true := by
  decide +kernel
def t146657 : CertTree := (.branch false t180349 [(2,t180350),(5,t180351),(7,t180352)])
theorem t146657_ok : checkTreeNode 11 72 11 [4,3,0,1,9,0,5,0,6,2] [] [] t146657 = true := by
  dsimp only [t146657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180349_ok,t180350_ok,t180351_ok,t180352_ok]
  decide +kernel
def t146656 : CertTree := (.advance 6 8 t180348)
theorem t146656_ok : checkTreeNode 11 72 11 [4,3,0,1,8,0,5,6,10,2] [] [] t146656 = true := by
  dsimp only [t146656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180348_ok]
  decide +kernel
def t146655 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t146655_ok : checkTreeNode 11 72 11 [4,3,0,1,8,10,5,6,0,2] [] [] t146655 = true := by
  decide +kernel
def t146654 : CertTree := (.conflictDup 2 4 6 8)
theorem t146654_ok : checkTreeNode 11 72 11 [4,3,10,1,8,0,5,6,0,2] [] [] t146654 = true := by
  decide +kernel
def t146653 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t146653_ok : checkTreeNode 11 72 11 [4,3,0,1,8,0,5,6,0,2] [10] [] t146653 = true := by
  decide +kernel
def t146652 : CertTree := (.advance 5 7 t180347)
theorem t146652_ok : checkTreeNode 11 72 11 [4,3,0,1,0,6,5,9,8,2] [] [] t146652 = true := by
  dsimp only [t146652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180347_ok]
  decide +kernel
def t146651 : CertTree := (.advance 5 7 t180346)
theorem t146651_ok : checkTreeNode 11 72 11 [4,3,0,1,8,6,5,0,10,2] [] [] t146651 = true := by
  dsimp only [t146651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180346_ok]
  decide +kernel
def t146650 : CertTree := (.conflictDup 3 6 6 8)
theorem t146650_ok : checkTreeNode 11 72 11 [4,3,0,1,8,6,5,10,0,2] [] [] t146650 = true := by
  decide +kernel
def t146649 : CertTree := (.conflictDup 2 4 5 7)
theorem t146649_ok : checkTreeNode 11 72 11 [4,3,10,1,8,6,5,0,0,2] [] [] t146649 = true := by
  decide +kernel
def t146648 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t146648_ok : checkTreeNode 11 72 11 [4,3,0,1,8,6,5,0,0,2] [10] [] t146648 = true := by
  decide +kernel
def t146647 : CertTree := (.conflictDup 5 7 7 9)
theorem t146647_ok : checkTreeNode 11 72 11 [4,3,0,1,0,5,10,9,6,2] [] [] t146647 = true := by
  decide +kernel
def t146646 : CertTree := (.conflictDup 4 6 7 9)
theorem t146646_ok : checkTreeNode 11 72 11 [4,3,0,1,10,5,0,9,6,2] [] [] t146646 = true := by
  decide +kernel
def t146645 : CertTree := (.conflictDup 0 3 7 10)
theorem t146645_ok : checkTreeNode 11 72 11 [4,3,10,1,0,5,0,9,6,2] [] [] t146645 = true := by
  decide +kernel
def t146644 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t146644_ok : checkTreeNode 11 72 11 [4,3,0,1,0,5,0,9,6,2] [10] [] t146644 = true := by
  decide +kernel
def t146643 : CertTree := (.branch false t180343 [(2,t180344),(4,t180345)])
theorem t146643_ok : checkTreeNode 11 72 11 [4,3,0,1,0,5,9,10,6,2] [] [] t146643 = true := by
  dsimp only [t146643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180343_ok,t180344_ok,t180345_ok]
  decide +kernel
def t146642 : CertTree := (.advance 3 5 t180342)
theorem t146642_ok : checkTreeNode 11 72 11 [4,3,0,1,10,5,9,0,6,2] [] [] t146642 = true := by
  dsimp only [t146642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180342_ok]
  decide +kernel
def t146641 : CertTree := (.conflictDup 1 4 5 7)
theorem t146641_ok : checkTreeNode 11 72 11 [4,3,10,1,0,5,9,0,6,2] [] [] t146641 = true := by
  decide +kernel
def t146640 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t146640_ok : checkTreeNode 11 72 11 [4,3,0,1,0,5,9,0,6,2] [10] [] t146640 = true := by
  decide +kernel
def t146639 : CertTree := (.branch false t180338 [(2,t180339),(6,t180340),(7,t180341)])
theorem t146639_ok : checkTreeNode 11 72 11 [4,3,0,1,9,5,0,0,6,2] [] [] t146639 = true := by
  dsimp only [t146639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180338_ok,t180339_ok,t180340_ok,t180341_ok]
  decide +kernel
def t146638 : CertTree := (.conflictDup 3 5 8 10)
theorem t146638_ok : checkTreeNode 11 72 11 [4,3,0,1,10,5,8,6,9,2] [] [] t146638 = true := by
  decide +kernel
def t146637 : CertTree := (.conflictDup 2 4 8 10)
theorem t146637_ok : checkTreeNode 11 72 11 [4,3,10,1,0,5,8,6,9,2] [] [] t146637 = true := by
  decide +kernel
def t146636 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t146636_ok : checkTreeNode 11 72 11 [4,3,0,1,0,5,8,6,9,2] [10] [] t146636 = true := by
  decide +kernel
def t146635 : CertTree := (.branch false t180335 [(2,t180336),(6,t180337)])
theorem t146635_ok : checkTreeNode 11 72 11 [4,3,0,1,8,5,0,6,10,2] [] [] t146635 = true := by
  dsimp only [t146635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180335_ok,t180336_ok,t180337_ok]
  decide +kernel
def t146634 : CertTree := (.branch false t180332 [(2,t180333),(8,t180334)])
theorem t146634_ok : checkTreeNode 11 72 11 [4,3,0,1,8,5,10,6,0,2] [] [] t146634 = true := by
  dsimp only [t146634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180332_ok,t180333_ok,t180334_ok]
  decide +kernel
def t146633 : CertTree := (.conflictDup 1 3 4 6)
theorem t146633_ok : checkTreeNode 11 72 11 [4,3,10,1,8,5,0,6,0,2] [] [] t146633 = true := by
  decide +kernel
def t146632 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t146632_ok : checkTreeNode 11 72 11 [4,3,0,1,8,5,0,6,0,2] [10] [] t146632 = true := by
  decide +kernel
def t146631 : CertTree := (.advance 5 7 t180331)
theorem t146631_ok : checkTreeNode 11 72 11 [4,3,0,1,0,5,6,9,8,2] [] [] t146631 = true := by
  dsimp only [t146631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180331_ok]
  decide +kernel
def t146630 : CertTree := (.branch false t180327 [(2,t180328),(5,t180329),(6,t180330)])
theorem t146630_ok : checkTreeNode 11 72 11 [4,3,0,1,5,0,0,9,8,2] [] [] t146630 = true := by
  dsimp only [t146630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180327_ok,t180328_ok,t180329_ok,t180330_ok]
  decide +kernel
def t146629 : CertTree := (.branch false t180323 [(2,t180324),(5,t180325),(7,t180326)])
theorem t146629_ok : checkTreeNode 11 72 11 [4,3,0,1,5,0,9,0,8,2] [] [] t146629 = true := by
  dsimp only [t146629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180323_ok,t180324_ok,t180325_ok,t180326_ok]
  decide +kernel
def t146628 : CertTree := (.branch false t180319 [(2,t180320),(6,t180321),(7,t180322)])
theorem t146628_ok : checkTreeNode 11 72 11 [4,3,0,1,5,9,0,0,8,2] [] [] t146628 = true := by
  dsimp only [t146628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180319_ok,t180320_ok,t180321_ok,t180322_ok]
  decide +kernel
def t146627 : CertTree := (.advance 8 10 t180318)
theorem t146627_ok : checkTreeNode 11 72 11 [4,3,0,1,5,0,10,8,9,2] [] [] t146627 = true := by
  dsimp only [t146627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180318_ok]
  decide +kernel
def t146626 : CertTree := (.advance 8 10 t180317)
theorem t146626_ok : checkTreeNode 11 72 11 [4,3,0,1,5,10,0,8,9,2] [] [] t146626 = true := by
  dsimp only [t146626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180317_ok]
  decide +kernel
def t146625 : CertTree := (.conflictDup 2 4 8 10)
theorem t146625_ok : checkTreeNode 11 72 11 [4,3,10,1,5,0,0,8,9,2] [] [] t146625 = true := by
  decide +kernel
def t146624 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t146624_ok : checkTreeNode 11 72 11 [4,3,0,1,5,0,0,8,9,2] [10] [] t146624 = true := by
  decide +kernel
def t146623 : CertTree := (.branch false t180314 [(2,t180315),(5,t180316)])
theorem t146623_ok : checkTreeNode 11 72 11 [4,3,0,1,5,0,9,8,10,2] [] [] t146623 = true := by
  dsimp only [t146623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180314_ok,t180315_ok,t180316_ok]
  decide +kernel
def t146622 : CertTree := (.branch false t180311 [(2,t180312),(8,t180313)])
theorem t146622_ok : checkTreeNode 11 72 11 [4,3,0,1,5,10,9,8,0,2] [] [] t146622 = true := by
  dsimp only [t146622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180311_ok,t180312_ok,t180313_ok]
  decide +kernel
def t146621 : CertTree := (.conflictDup 0 3 6 8)
theorem t146621_ok : checkTreeNode 11 72 11 [4,3,10,1,5,0,9,8,0,2] [] [] t146621 = true := by
  decide +kernel
def t146620 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t146620_ok : checkTreeNode 11 72 11 [4,3,0,1,5,0,9,8,0,2] [10] [] t146620 = true := by
  decide +kernel
def t146619 : CertTree := (.branch false t180308 [(2,t180309),(6,t180310)])
theorem t146619_ok : checkTreeNode 11 72 11 [4,3,0,1,5,9,0,8,10,2] [] [] t146619 = true := by
  dsimp only [t146619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180308_ok,t180309_ok,t180310_ok]
  decide +kernel
def t146618 : CertTree := (.branch false t180305 [(2,t180306),(8,t180307)])
theorem t146618_ok : checkTreeNode 11 72 11 [4,3,0,1,5,9,10,8,0,2] [] [] t146618 = true := by
  dsimp only [t146618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180305_ok,t180306_ok,t180307_ok]
  decide +kernel
def t146617 : CertTree := (.conflictDup 1 4 4 6)
theorem t146617_ok : checkTreeNode 11 72 11 [4,3,10,1,5,9,0,8,0,2] [] [] t146617 = true := by
  decide +kernel
def t146616 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t146616_ok : checkTreeNode 11 72 11 [4,3,0,1,5,9,0,8,0,2] [10] [] t146616 = true := by
  decide +kernel
def t146615 : CertTree := (.advance 8 10 t180304)
theorem t146615_ok : checkTreeNode 11 72 11 [4,3,0,1,5,0,8,10,9,2] [] [] t146615 = true := by
  dsimp only [t146615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180304_ok]
  decide +kernel
def t146614 : CertTree := (.advance 8 10 t180303)
theorem t146614_ok : checkTreeNode 11 72 11 [4,3,0,1,5,10,8,0,9,2] [] [] t146614 = true := by
  dsimp only [t146614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180303_ok]
  decide +kernel
def t146613 : CertTree := (.conflictDup 2 4 8 10)
theorem t146613_ok : checkTreeNode 11 72 11 [4,3,10,1,5,0,8,0,9,2] [] [] t146613 = true := by
  decide +kernel
def t146612 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146612_ok : checkTreeNode 11 72 11 [4,3,0,1,5,0,8,0,9,2] [10] [] t146612 = true := by
  decide +kernel
def t146611 : CertTree := (.branch false t180300 [(2,t180301),(5,t180302)])
theorem t146611_ok : checkTreeNode 11 72 11 [4,3,0,1,5,0,8,9,10,2] [] [] t146611 = true := by
  dsimp only [t146611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180300_ok,t180301_ok,t180302_ok]
  decide +kernel
def t146610 : CertTree := (.branch false t180297 [(2,t180298),(8,t180299)])
theorem t146610_ok : checkTreeNode 11 72 11 [4,3,0,1,5,10,8,9,0,2] [] [] t146610 = true := by
  dsimp only [t146610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180297_ok,t180298_ok,t180299_ok]
  decide +kernel
def t146609 : CertTree := (.conflictDup 0 3 6 8)
theorem t146609_ok : checkTreeNode 11 72 11 [4,3,10,1,5,0,8,9,0,2] [] [] t146609 = true := by
  decide +kernel
def t146608 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t146608_ok : checkTreeNode 11 72 11 [4,3,0,1,5,0,8,9,0,2] [10] [] t146608 = true := by
  decide +kernel
def t146607 : CertTree := (.branch false t180294 [(2,t180295),(7,t180296)])
theorem t146607_ok : checkTreeNode 11 72 11 [4,3,0,1,5,9,8,0,10,2] [] [] t146607 = true := by
  dsimp only [t146607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180294_ok,t180295_ok,t180296_ok]
  decide +kernel
def t146606 : CertTree := (.branch false t180291 [(2,t180292),(8,t180293)])
theorem t146606_ok : checkTreeNode 11 72 11 [4,3,0,1,5,9,8,10,0,2] [] [] t146606 = true := by
  dsimp only [t146606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180291_ok,t180292_ok,t180293_ok]
  decide +kernel
def t146605 : CertTree := (.conflictDup 0 3 5 7)
theorem t146605_ok : checkTreeNode 11 72 11 [4,3,10,1,5,9,8,0,0,2] [] [] t146605 = true := by
  decide +kernel
def t146604 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t146604_ok : checkTreeNode 11 72 11 [4,3,0,1,5,9,8,0,0,2] [10] [] t146604 = true := by
  decide +kernel
def t146603 : CertTree := (.advance 8 10 t180290)
theorem t146603_ok : checkTreeNode 11 72 11 [4,3,0,1,5,8,0,10,9,2] [] [] t146603 = true := by
  dsimp only [t146603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180290_ok]
  decide +kernel
def t146602 : CertTree := (.advance 8 10 t180289)
theorem t146602_ok : checkTreeNode 11 72 11 [4,3,0,1,5,8,10,0,9,2] [] [] t146602 = true := by
  dsimp only [t146602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180289_ok]
  decide +kernel
def t146601 : CertTree := (.conflictDup 2 4 8 10)
theorem t146601_ok : checkTreeNode 11 72 11 [4,3,10,1,5,8,0,0,9,2] [] [] t146601 = true := by
  decide +kernel
def t146600 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t146600_ok : checkTreeNode 11 72 11 [4,3,0,1,5,8,0,0,9,2] [10] [] t146600 = true := by
  decide +kernel
def t146599 : CertTree := (.branch false t180286 [(2,t180287),(6,t180288)])
theorem t146599_ok : checkTreeNode 11 72 11 [4,3,0,1,5,8,0,9,10,2] [] [] t146599 = true := by
  dsimp only [t146599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180286_ok,t180287_ok,t180288_ok]
  decide +kernel
def t146598 : CertTree := (.branch false t180283 [(2,t180284),(8,t180285)])
theorem t146598_ok : checkTreeNode 11 72 11 [4,3,0,1,5,8,10,9,0,2] [] [] t146598 = true := by
  dsimp only [t146598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180283_ok,t180284_ok,t180285_ok]
  decide +kernel
def t146597 : CertTree := (.conflictDup 1 3 4 6)
theorem t146597_ok : checkTreeNode 11 72 11 [4,3,10,1,5,8,0,9,0,2] [] [] t146597 = true := by
  decide +kernel
def t146596 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t146596_ok : checkTreeNode 11 72 11 [4,3,0,1,5,8,0,9,0,2] [10] [] t146596 = true := by
  decide +kernel
def t146595 : CertTree := (.branch false t180280 [(2,t180281),(7,t180282)])
theorem t146595_ok : checkTreeNode 11 72 11 [4,3,0,1,5,8,9,0,10,2] [] [] t146595 = true := by
  dsimp only [t146595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180280_ok,t180281_ok,t180282_ok]
  decide +kernel
def t146594 : CertTree := (.dual 10000 [(909,p 0x54a4a0524e34618828c2),(4546,p 0x4a52)] [])
theorem t146594_ok : checkTreeNode 11 72 11 [4,3,0,1,5,8,9,10,0,2] [] [] t146594 = true := by
  decide +kernel
def t146593 : CertTree := (.conflictDup 0 3 5 7)
theorem t146593_ok : checkTreeNode 11 72 11 [4,3,10,1,5,8,9,0,0,2] [] [] t146593 = true := by
  decide +kernel
def t146592 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t146592_ok : checkTreeNode 11 72 11 [4,3,0,1,5,8,9,0,0,2] [10] [] t146592 = true := by
  decide +kernel
def t107457 : CertTree := (.branch false t146662 [(2,t146663),(4,t146664),(5,t146665)])
theorem t107457_ok : checkTreeNode 11 72 10 [4,3,0,1,0,0,5,9,6,2] [] [] t107457 = true := by
  dsimp only [t107457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146662_ok,t146663_ok,t146664_ok,t146665_ok]
  decide +kernel
def t107456 : CertTree := (.branch false t146658 [(2,t146659),(4,t146660),(7,t146661)])
theorem t107456_ok : checkTreeNode 11 72 10 [4,3,0,1,0,9,5,0,6,2] [] [] t107456 = true := by
  dsimp only [t107456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146658_ok,t146659_ok,t146660_ok,t146661_ok]
  decide +kernel
def t107455 : CertTree := (.advance 3 5 t146657)
theorem t107455_ok : checkTreeNode 11 72 10 [4,3,0,1,9,0,5,0,6,2] [] [] t107455 = true := by
  dsimp only [t107455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146657_ok]
  decide +kernel
def t107454 : CertTree := (.dual 10 [(1,p 0x54a41c7962948),(4,p 0x84207962948)] [])
theorem t107454_ok : checkTreeNode 11 72 10 [4,3,9,1,0,0,5,0,6,2] [] [] t107454 = true := by
  decide +kernel
def t107453 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t107453_ok : checkTreeNode 11 72 10 [4,3,0,1,0,0,5,0,6,2] [9] [] t107453 = true := by
  decide +kernel
def t107452 : CertTree := (.conflictDup 5 7 7 9)
theorem t107452_ok : checkTreeNode 11 72 10 [4,3,0,1,0,9,5,6,8,2] [] [] t107452 = true := by
  decide +kernel
def t107451 : CertTree := (.conflictDup 3 5 8 10)
theorem t107451_ok : checkTreeNode 11 72 10 [4,3,0,1,9,0,5,6,8,2] [] [] t107451 = true := by
  decide +kernel
def t107450 : CertTree := (.conflictDup 2 4 8 10)
theorem t107450_ok : checkTreeNode 11 72 10 [4,3,9,1,0,0,5,6,8,2] [] [] t107450 = true := by
  decide +kernel
def t107449 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t107449_ok : checkTreeNode 11 72 10 [4,3,0,1,0,0,5,6,8,2] [9] [] t107449 = true := by
  decide +kernel
def t107448 : CertTree := (.conflictDup 6 8 8 10)
theorem t107448_ok : checkTreeNode 11 72 10 [4,3,0,1,0,8,5,6,9,2] [] [] t107448 = true := by
  decide +kernel
def t107447 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t107447_ok : checkTreeNode 11 72 10 [4,3,0,1,9,8,5,6,0,2] [] [] t107447 = true := by
  decide +kernel
def t107446 : CertTree := (.conflictDup 1 4 5 7)
theorem t107446_ok : checkTreeNode 11 72 10 [4,3,9,1,0,8,5,6,0,2] [] [] t107446 = true := by
  decide +kernel
def t107445 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107445_ok : checkTreeNode 11 72 10 [4,3,0,1,0,8,5,6,0,2] [9] [] t107445 = true := by
  decide +kernel
def t107444 : CertTree := (.branch false t146653 [(2,t146654),(5,t146655),(8,t146656)])
theorem t107444_ok : checkTreeNode 11 72 10 [4,3,0,1,8,0,5,6,0,2] [] [] t107444 = true := by
  dsimp only [t107444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146653_ok,t146654_ok,t146655_ok,t146656_ok]
  decide +kernel
def t107443 : CertTree := (.advance 8 10 t146652)
theorem t107443_ok : checkTreeNode 11 72 10 [4,3,0,1,0,6,5,9,8,2] [] [] t107443 = true := by
  dsimp only [t107443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146652_ok]
  decide +kernel
def t107442 : CertTree := (.conflictDup 3 5 8 10)
theorem t107442_ok : checkTreeNode 11 72 10 [4,3,0,1,9,6,5,0,8,2] [] [] t107442 = true := by
  decide +kernel
def t107441 : CertTree := (.conflictDup 2 4 8 10)
theorem t107441_ok : checkTreeNode 11 72 10 [4,3,9,1,0,6,5,0,8,2] [] [] t107441 = true := by
  decide +kernel
def t107440 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107440_ok : checkTreeNode 11 72 10 [4,3,0,1,0,6,5,0,8,2] [9] [] t107440 = true := by
  decide +kernel
def t107439 : CertTree := (.conflictDup 5 7 8 10)
theorem t107439_ok : checkTreeNode 11 72 10 [4,3,0,1,0,6,5,8,9,2] [] [] t107439 = true := by
  decide +kernel
def t107438 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t107438_ok : checkTreeNode 11 72 10 [4,3,0,1,9,6,5,8,0,2] [] [] t107438 = true := by
  decide +kernel
def t107437 : CertTree := (.conflictDup 1 4 6 8)
theorem t107437_ok : checkTreeNode 11 72 10 [4,3,9,1,0,6,5,8,0,2] [] [] t107437 = true := by
  decide +kernel
def t107436 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107436_ok : checkTreeNode 11 72 10 [4,3,0,1,0,6,5,8,0,2] [9] [] t107436 = true := by
  decide +kernel
def t107435 : CertTree := (.branch false t146648 [(2,t146649),(7,t146650),(8,t146651)])
theorem t107435_ok : checkTreeNode 11 72 10 [4,3,0,1,8,6,5,0,0,2] [] [] t107435 = true := by
  dsimp only [t107435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146648_ok,t146649_ok,t146650_ok,t146651_ok]
  decide +kernel
def t107434 : CertTree := (.branch false t146644 [(2,t146645),(4,t146646),(6,t146647)])
theorem t107434_ok : checkTreeNode 11 72 10 [4,3,0,1,0,5,0,9,6,2] [] [] t107434 = true := by
  dsimp only [t107434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146644_ok,t146645_ok,t146646_ok,t146647_ok]
  decide +kernel
def t107433 : CertTree := (.branch false t146640 [(2,t146641),(4,t146642),(7,t146643)])
theorem t107433_ok : checkTreeNode 11 72 10 [4,3,0,1,0,5,9,0,6,2] [] [] t107433 = true := by
  dsimp only [t107433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146640_ok,t146641_ok,t146642_ok,t146643_ok]
  decide +kernel
def t107432 : CertTree := (.advance 3 5 t146639)
theorem t107432_ok : checkTreeNode 11 72 10 [4,3,0,1,9,5,0,0,6,2] [] [] t107432 = true := by
  dsimp only [t107432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146639_ok]
  decide +kernel
def t107431 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t107431_ok : checkTreeNode 11 72 10 [4,3,9,1,0,5,0,0,6,2] [] [] t107431 = true := by
  decide +kernel
def t107430 : CertTree := (.dual 9998 [(1034,p 0x55520e61e39482c418820c2),(345,p 0x5511ce61a314824418820c2),(345,p 0xa9e39cc34629020c6)] [])
theorem t107430_ok : checkTreeNode 11 72 10 [4,3,0,1,0,5,0,0,6,2] [9] [] t107430 = true := by
  decide +kernel
def t107429 : CertTree := (.conflictDup 5 7 7 9)
theorem t107429_ok : checkTreeNode 11 72 10 [4,3,0,1,0,5,9,6,8,2] [] [] t107429 = true := by
  decide +kernel
def t107428 : CertTree := (.conflictDup 3 5 8 10)
theorem t107428_ok : checkTreeNode 11 72 10 [4,3,0,1,9,5,0,6,8,2] [] [] t107428 = true := by
  decide +kernel
def t107427 : CertTree := (.conflictDup 2 4 8 10)
theorem t107427_ok : checkTreeNode 11 72 10 [4,3,9,1,0,5,0,6,8,2] [] [] t107427 = true := by
  decide +kernel
def t107426 : CertTree := (.dual 9998 [(1034,p 0x1520e61e39482c418820c2),(345,p 0x111ce61a314824418820c2),(345,p 0x1e39cc34629020c6)] [])
theorem t107426_ok : checkTreeNode 11 72 10 [4,3,0,1,0,5,0,6,8,2] [9] [] t107426 = true := by
  decide +kernel
def t107425 : CertTree := (.branch false t146636 [(2,t146637),(4,t146638)])
theorem t107425_ok : checkTreeNode 11 72 10 [4,3,0,1,0,5,8,6,9,2] [] [] t107425 = true := by
  dsimp only [t107425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146636_ok,t146637_ok,t146638_ok]
  decide +kernel
def t107424 : CertTree := (.conflictDup 4 6 6 8)
theorem t107424_ok : checkTreeNode 11 72 10 [4,3,0,1,9,5,8,6,0,2] [] [] t107424 = true := by
  decide +kernel
def t107423 : CertTree := (.conflictDup 1 4 5 7)
theorem t107423_ok : checkTreeNode 11 72 10 [4,3,9,1,0,5,8,6,0,2] [] [] t107423 = true := by
  decide +kernel
def t107422 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107422_ok : checkTreeNode 11 72 10 [4,3,0,1,0,5,8,6,0,2] [9] [] t107422 = true := by
  decide +kernel
def t107421 : CertTree := (.branch false t146632 [(2,t146633),(6,t146634),(8,t146635)])
theorem t107421_ok : checkTreeNode 11 72 10 [4,3,0,1,8,5,0,6,0,2] [] [] t107421 = true := by
  dsimp only [t107421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146632_ok,t146633_ok,t146634_ok,t146635_ok]
  decide +kernel
def t107420 : CertTree := (.advance 8 10 t146631)
theorem t107420_ok : checkTreeNode 11 72 10 [4,3,0,1,0,5,6,9,8,2] [] [] t107420 = true := by
  dsimp only [t107420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146631_ok]
  decide +kernel
def t107419 : CertTree := (.conflictDup 3 5 8 10)
theorem t107419_ok : checkTreeNode 11 72 10 [4,3,0,1,9,5,6,0,8,2] [] [] t107419 = true := by
  decide +kernel
def t107418 : CertTree := (.conflictDup 2 4 8 10)
theorem t107418_ok : checkTreeNode 11 72 10 [4,3,9,1,0,5,6,0,8,2] [] [] t107418 = true := by
  decide +kernel
def t107417 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107417_ok : checkTreeNode 11 72 10 [4,3,0,1,0,5,6,0,8,2] [9] [] t107417 = true := by
  decide +kernel
def t107416 : CertTree := (.conflictDup 5 7 8 10)
theorem t107416_ok : checkTreeNode 11 72 10 [4,3,0,1,0,5,6,8,9,2] [] [] t107416 = true := by
  decide +kernel
def t107415 : CertTree := (.conflictDup 4 6 6 8)
theorem t107415_ok : checkTreeNode 11 72 10 [4,3,0,1,9,5,6,8,0,2] [] [] t107415 = true := by
  decide +kernel
def t107414 : CertTree := (.dual 4 [(1,p 0xa4a4314a),(1,p 0xa4a4294a),(1,p 0x294a)] [])
theorem t107414_ok : checkTreeNode 11 72 10 [4,3,9,1,0,5,6,8,0,2] [] [] t107414 = true := by
  decide +kernel
def t107413 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107413_ok : checkTreeNode 11 72 10 [4,3,0,1,0,5,6,8,0,2] [9] [] t107413 = true := by
  decide +kernel
def t107412 : CertTree := (.advance 8 10 t146630)
theorem t107412_ok : checkTreeNode 11 72 10 [4,3,0,1,5,0,0,9,8,2] [] [] t107412 = true := by
  dsimp only [t107412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146630_ok]
  decide +kernel
def t107411 : CertTree := (.advance 8 10 t146629)
theorem t107411_ok : checkTreeNode 11 72 10 [4,3,0,1,5,0,9,0,8,2] [] [] t107411 = true := by
  dsimp only [t107411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146629_ok]
  decide +kernel
def t107410 : CertTree := (.advance 8 10 t146628)
theorem t107410_ok : checkTreeNode 11 72 10 [4,3,0,1,5,9,0,0,8,2] [] [] t107410 = true := by
  dsimp only [t107410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146628_ok]
  decide +kernel
def t107409 : CertTree := (.conflictDup 2 4 8 10)
theorem t107409_ok : checkTreeNode 11 72 10 [4,3,9,1,5,0,0,0,8,2] [] [] t107409 = true := by
  decide +kernel
def t107408 : CertTree := (.dual 10001 [(556,p 0x55544731431882c518828c2),(555,p 0x5513c731431882c518828c2),(3889,p 0x89e318c)] [])
theorem t107408_ok : checkTreeNode 11 72 10 [4,3,0,1,5,0,0,0,8,2] [9] [] t107408 = true := by
  decide +kernel
def t107407 : CertTree := (.branch false t146624 [(2,t146625),(5,t146626),(6,t146627)])
theorem t107407_ok : checkTreeNode 11 72 10 [4,3,0,1,5,0,0,8,9,2] [] [] t107407 = true := by
  dsimp only [t107407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146624_ok,t146625_ok,t146626_ok,t146627_ok]
  decide +kernel
def t107406 : CertTree := (.branch false t146620 [(2,t146621),(5,t146622),(8,t146623)])
theorem t107406_ok : checkTreeNode 11 72 10 [4,3,0,1,5,0,9,8,0,2] [] [] t107406 = true := by
  dsimp only [t107406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146620_ok,t146621_ok,t146622_ok,t146623_ok]
  decide +kernel
def t107405 : CertTree := (.branch false t146616 [(2,t146617),(6,t146618),(8,t146619)])
theorem t107405_ok : checkTreeNode 11 72 10 [4,3,0,1,5,9,0,8,0,2] [] [] t107405 = true := by
  dsimp only [t107405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146616_ok,t146617_ok,t146618_ok,t146619_ok]
  decide +kernel
def t107404 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t107404_ok : checkTreeNode 11 72 10 [4,3,9,1,5,0,0,8,0,2] [] [] t107404 = true := by
  decide +kernel
def t107403 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t107403_ok : checkTreeNode 11 72 10 [4,3,0,1,5,0,0,8,0,2] [9] [] t107403 = true := by
  decide +kernel
def t107402 : CertTree := (.branch false t146612 [(2,t146613),(5,t146614),(7,t146615)])
theorem t107402_ok : checkTreeNode 11 72 10 [4,3,0,1,5,0,8,0,9,2] [] [] t107402 = true := by
  dsimp only [t107402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146612_ok,t146613_ok,t146614_ok,t146615_ok]
  decide +kernel
def t107401 : CertTree := (.branch false t146608 [(2,t146609),(5,t146610),(8,t146611)])
theorem t107401_ok : checkTreeNode 11 72 10 [4,3,0,1,5,0,8,9,0,2] [] [] t107401 = true := by
  dsimp only [t107401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146608_ok,t146609_ok,t146610_ok,t146611_ok]
  decide +kernel
def t107400 : CertTree := (.branch false t146604 [(2,t146605),(7,t146606),(8,t146607)])
theorem t107400_ok : checkTreeNode 11 72 10 [4,3,0,1,5,9,8,0,0,2] [] [] t107400 = true := by
  dsimp only [t107400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146604_ok,t146605_ok,t146606_ok,t146607_ok]
  decide +kernel
def t107399 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t107399_ok : checkTreeNode 11 72 10 [4,3,9,1,5,0,8,0,0,2] [] [] t107399 = true := by
  decide +kernel
def t107398 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t107398_ok : checkTreeNode 11 72 10 [4,3,0,1,5,0,8,0,0,2] [9] [] t107398 = true := by
  decide +kernel
def t107397 : CertTree := (.branch false t146600 [(2,t146601),(6,t146602),(7,t146603)])
theorem t107397_ok : checkTreeNode 11 72 10 [4,3,0,1,5,8,0,0,9,2] [] [] t107397 = true := by
  dsimp only [t107397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146600_ok,t146601_ok,t146602_ok,t146603_ok]
  decide +kernel
def t107396 : CertTree := (.branch false t146596 [(2,t146597),(6,t146598),(8,t146599)])
theorem t107396_ok : checkTreeNode 11 72 10 [4,3,0,1,5,8,0,9,0,2] [] [] t107396 = true := by
  dsimp only [t107396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146596_ok,t146597_ok,t146598_ok,t146599_ok]
  decide +kernel
def t107395 : CertTree := (.branch false t146592 [(2,t146593),(7,t146594),(8,t146595)])
theorem t107395_ok : checkTreeNode 11 72 10 [4,3,0,1,5,8,9,0,0,2] [] [] t107395 = true := by
  dsimp only [t107395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146592_ok,t146593_ok,t146594_ok,t146595_ok]
  decide +kernel
def t107394 : CertTree := (.conflictDup 1 4 4 6)
theorem t107394_ok : checkTreeNode 11 72 10 [4,3,9,1,5,8,0,0,0,2] [] [] t107394 = true := by
  decide +kernel
def t107393 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t107393_ok : checkTreeNode 11 72 10 [4,3,0,1,5,8,0,0,0,2] [9] [] t107393 = true := by
  decide +kernel
def t68017 : CertTree := (.branch false t107453 [(2,t107454),(4,t107455),(5,t107456),(7,t107457)])
theorem t68017_ok : checkTreeNode 11 72 9 [4,3,0,1,0,0,5,0,6,2] [] [] t68017 = true := by
  dsimp only [t68017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107453_ok,t107454_ok,t107455_ok,t107456_ok,t107457_ok]
  decide +kernel
def t68016 : CertTree := (.branch false t107449 [(2,t107450),(4,t107451),(5,t107452)])
theorem t68016_ok : checkTreeNode 11 72 9 [4,3,0,1,0,0,5,6,8,2] [] [] t68016 = true := by
  dsimp only [t68016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107449_ok,t107450_ok,t107451_ok,t107452_ok]
  decide +kernel
def t68015 : CertTree := (.branch false t107445 [(2,t107446),(4,t107447),(8,t107448)])
theorem t68015_ok : checkTreeNode 11 72 9 [4,3,0,1,0,8,5,6,0,2] [] [] t68015 = true := by
  dsimp only [t68015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107445_ok,t107446_ok,t107447_ok,t107448_ok]
  decide +kernel
def t68014 : CertTree := (.advance 3 5 t107444)
theorem t68014_ok : checkTreeNode 11 72 9 [4,3,0,1,8,0,5,6,0,2] [] [] t68014 = true := by
  dsimp only [t68014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107444_ok]
  decide +kernel
def t68013 : CertTree := (.conflictDup 1 3 6 8)
theorem t68013_ok : checkTreeNode 11 72 9 [4,3,8,1,0,0,5,6,0,2] [] [] t68013 = true := by
  decide +kernel
def t68012 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t68012_ok : checkTreeNode 11 72 9 [4,3,0,1,0,0,5,6,0,2] [8] [] t68012 = true := by
  decide +kernel
def t68011 : CertTree := (.branch false t107440 [(2,t107441),(4,t107442),(7,t107443)])
theorem t68011_ok : checkTreeNode 11 72 9 [4,3,0,1,0,6,5,0,8,2] [] [] t68011 = true := by
  dsimp only [t68011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107440_ok,t107441_ok,t107442_ok,t107443_ok]
  decide +kernel
def t68010 : CertTree := (.branch false t107436 [(2,t107437),(4,t107438),(8,t107439)])
theorem t68010_ok : checkTreeNode 11 72 9 [4,3,0,1,0,6,5,8,0,2] [] [] t68010 = true := by
  dsimp only [t68010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107436_ok,t107437_ok,t107438_ok,t107439_ok]
  decide +kernel
def t68009 : CertTree := (.advance 3 5 t107435)
theorem t68009_ok : checkTreeNode 11 72 9 [4,3,0,1,8,6,5,0,0,2] [] [] t68009 = true := by
  dsimp only [t68009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107435_ok]
  decide +kernel
def t68008 : CertTree := (.conflictDup 1 3 5 7)
theorem t68008_ok : checkTreeNode 11 72 9 [4,3,8,1,0,6,5,0,0,2] [] [] t68008 = true := by
  decide +kernel
def t68007 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t68007_ok : checkTreeNode 11 72 9 [4,3,0,1,0,6,5,0,0,2] [8] [] t68007 = true := by
  decide +kernel
def t68006 : CertTree := (.branch false t107430 [(2,t107431),(4,t107432),(6,t107433),(7,t107434)])
theorem t68006_ok : checkTreeNode 11 72 9 [4,3,0,1,0,5,0,0,6,2] [] [] t68006 = true := by
  dsimp only [t68006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107430_ok,t107431_ok,t107432_ok,t107433_ok,t107434_ok]
  decide +kernel
def t68005 : CertTree := (.branch false t107426 [(2,t107427),(4,t107428),(6,t107429)])
theorem t68005_ok : checkTreeNode 11 72 9 [4,3,0,1,0,5,0,6,8,2] [] [] t68005 = true := by
  dsimp only [t68005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107426_ok,t107427_ok,t107428_ok,t107429_ok]
  decide +kernel
def t68004 : CertTree := (.branch false t107422 [(2,t107423),(4,t107424),(8,t107425)])
theorem t68004_ok : checkTreeNode 11 72 9 [4,3,0,1,0,5,8,6,0,2] [] [] t68004 = true := by
  dsimp only [t68004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107422_ok,t107423_ok,t107424_ok,t107425_ok]
  decide +kernel
def t68003 : CertTree := (.advance 3 5 t107421)
theorem t68003_ok : checkTreeNode 11 72 9 [4,3,0,1,8,5,0,6,0,2] [] [] t68003 = true := by
  dsimp only [t68003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107421_ok]
  decide +kernel
def t68002 : CertTree := (.dual 8 [(1,p 0x2a525044839868c520528c2944),(1,p 0xa94941120e6162948)] [])
theorem t68002_ok : checkTreeNode 11 72 9 [4,3,8,1,0,5,0,6,0,2] [] [] t68002 = true := by
  decide +kernel
def t68001 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t68001_ok : checkTreeNode 11 72 9 [4,3,0,1,0,5,0,6,0,2] [8] [] t68001 = true := by
  decide +kernel
def t68000 : CertTree := (.branch false t107417 [(2,t107418),(4,t107419),(7,t107420)])
theorem t68000_ok : checkTreeNode 11 72 9 [4,3,0,1,0,5,6,0,8,2] [] [] t68000 = true := by
  dsimp only [t68000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107417_ok,t107418_ok,t107419_ok,t107420_ok]
  decide +kernel
def t67999 : CertTree := (.branch false t107413 [(2,t107414),(4,t107415),(8,t107416)])
theorem t67999_ok : checkTreeNode 11 72 9 [4,3,0,1,0,5,6,8,0,2] [] [] t67999 = true := by
  dsimp only [t67999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107413_ok,t107414_ok,t107415_ok,t107416_ok]
  decide +kernel
def t67998 : CertTree := (.dual 9998 [(714,p 0x555290714830841442083c718830c2),(2143,p 0x2a4210)] [])
theorem t67998_ok : checkTreeNode 11 72 9 [4,3,0,1,8,5,6,0,0,2] [] [] t67998 = true := by
  decide +kernel
def t67997 : CertTree := (.conflictDup 1 3 5 7)
theorem t67997_ok : checkTreeNode 11 72 9 [4,3,8,1,0,5,6,0,0,2] [] [] t67997 = true := by
  decide +kernel
def t67996 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t67996_ok : checkTreeNode 11 72 9 [4,3,0,1,0,5,6,0,0,2] [8] [] t67996 = true := by
  decide +kernel
def t67995 : CertTree := (.branch false t107408 [(2,t107409),(5,t107410),(6,t107411),(7,t107412)])
theorem t67995_ok : checkTreeNode 11 72 9 [4,3,0,1,5,0,0,0,8,2] [] [] t67995 = true := by
  dsimp only [t67995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107408_ok,t107409_ok,t107410_ok,t107411_ok,t107412_ok]
  decide +kernel
def t67994 : CertTree := (.branch false t107403 [(2,t107404),(5,t107405),(6,t107406),(8,t107407)])
theorem t67994_ok : checkTreeNode 11 72 9 [4,3,0,1,5,0,0,8,0,2] [] [] t67994 = true := by
  dsimp only [t67994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107403_ok,t107404_ok,t107405_ok,t107406_ok,t107407_ok]
  decide +kernel
def t67993 : CertTree := (.branch false t107398 [(2,t107399),(5,t107400),(7,t107401),(8,t107402)])
theorem t67993_ok : checkTreeNode 11 72 9 [4,3,0,1,5,0,8,0,0,2] [] [] t67993 = true := by
  dsimp only [t67993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107398_ok,t107399_ok,t107400_ok,t107401_ok,t107402_ok]
  decide +kernel
def t67992 : CertTree := (.branch false t107393 [(2,t107394),(6,t107395),(7,t107396),(8,t107397)])
theorem t67992_ok : checkTreeNode 11 72 9 [4,3,0,1,5,8,0,0,0,2] [] [] t67992 = true := by
  dsimp only [t67992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107393_ok,t107394_ok,t107395_ok,t107396_ok,t107397_ok]
  decide +kernel
def t67991 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t67991_ok : checkTreeNode 11 72 9 [4,3,8,1,5,0,0,0,0,2] [] [] t67991 = true := by
  decide +kernel
def t67990 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t67990_ok : checkTreeNode 11 72 9 [4,3,0,1,5,0,0,0,0,2] [8] [] t67990 = true := by
  decide +kernel
def t36403 : CertTree := (.advance 8 10 t68017)
theorem t36403_ok : checkTreeNode 11 72 8 [4,3,0,1,0,0,5,0,6,2] [] [] t36403 = true := by
  dsimp only [t36403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68017_ok]
  decide +kernel
def t36402 : CertTree := (.branch false t68012 [(2,t68013),(4,t68014),(5,t68015),(8,t68016)])
theorem t36402_ok : checkTreeNode 11 72 8 [4,3,0,1,0,0,5,6,0,2] [] [] t36402 = true := by
  dsimp only [t36402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68012_ok,t68013_ok,t68014_ok,t68015_ok,t68016_ok]
  decide +kernel
def t36401 : CertTree := (.branch false t68007 [(2,t68008),(4,t68009),(7,t68010),(8,t68011)])
theorem t36401_ok : checkTreeNode 11 72 8 [4,3,0,1,0,6,5,0,0,2] [] [] t36401 = true := by
  dsimp only [t36401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68007_ok,t68008_ok,t68009_ok,t68010_ok,t68011_ok]
  decide +kernel
def t36400 : CertTree := (.advance 8 10 t68006)
theorem t36400_ok : checkTreeNode 11 72 8 [4,3,0,1,0,5,0,0,6,2] [] [] t36400 = true := by
  dsimp only [t36400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68006_ok]
  decide +kernel
def t36399 : CertTree := (.branch false t68001 [(2,t68002),(4,t68003),(6,t68004),(8,t68005)])
theorem t36399_ok : checkTreeNode 11 72 8 [4,3,0,1,0,5,0,6,0,2] [] [] t36399 = true := by
  dsimp only [t36399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68001_ok,t68002_ok,t68003_ok,t68004_ok,t68005_ok]
  decide +kernel
def t36398 : CertTree := (.branch false t67996 [(2,t67997),(4,t67998),(7,t67999),(8,t68000)])
theorem t36398_ok : checkTreeNode 11 72 8 [4,3,0,1,0,5,6,0,0,2] [] [] t36398 = true := by
  dsimp only [t36398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67996_ok,t67997_ok,t67998_ok,t67999_ok,t68000_ok]
  decide +kernel
def t36397 : CertTree := (.branch false t67990 [(2,t67991),(5,t67992),(6,t67993),(7,t67994),(8,t67995)])
theorem t36397_ok : checkTreeNode 11 72 8 [4,3,0,1,5,0,0,0,0,2] [] [] t36397 = true := by
  dsimp only [t36397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67990_ok,t67991_ok,t67992_ok,t67993_ok,t67994_ok,t67995_ok]
  decide +kernel
def t16841 : CertTree := (.advance 0 2 t36403)
theorem t16841_ok : checkTreeNode 11 72 7 [4,3,0,1,0,0,5,0,6,2] [] [] t16841 = true := by
  dsimp only [t16841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36403_ok]
  decide +kernel
def t16840 : CertTree := (.advance 0 2 t36402)
theorem t16840_ok : checkTreeNode 11 72 7 [4,3,0,1,0,0,5,6,0,2] [] [] t16840 = true := by
  dsimp only [t16840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36402_ok]
  decide +kernel
def t16839 : CertTree := (.advance 0 2 t36401)
theorem t16839_ok : checkTreeNode 11 72 7 [4,3,0,1,0,6,5,0,0,2] [] [] t16839 = true := by
  dsimp only [t16839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36401_ok]
  decide +kernel
def t16838 : CertTree := (.conflictDup 0 2 3 5)
theorem t16838_ok : checkTreeNode 11 72 7 [4,3,0,1,6,0,5,0,0,2] [] [] t16838 = true := by
  decide +kernel
def t16837 : CertTree := (.conflictDup 0 2 2 4)
theorem t16837_ok : checkTreeNode 11 72 7 [4,3,6,1,0,0,5,0,0,2] [] [] t16837 = true := by
  decide +kernel
def t16836 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t16836_ok : checkTreeNode 11 72 7 [4,3,0,1,0,0,5,0,0,2] [6] [] t16836 = true := by
  decide +kernel
def t16835 : CertTree := (.advance 0 2 t36400)
theorem t16835_ok : checkTreeNode 11 72 7 [4,3,0,1,0,5,0,0,6,2] [] [] t16835 = true := by
  dsimp only [t16835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36400_ok]
  decide +kernel
def t16834 : CertTree := (.advance 0 2 t36399)
theorem t16834_ok : checkTreeNode 11 72 7 [4,3,0,1,0,5,0,6,0,2] [] [] t16834 = true := by
  dsimp only [t16834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36399_ok]
  decide +kernel
def t16833 : CertTree := (.advance 0 2 t36398)
theorem t16833_ok : checkTreeNode 11 72 7 [4,3,0,1,0,5,6,0,0,2] [] [] t16833 = true := by
  dsimp only [t16833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36398_ok]
  decide +kernel
def t16832 : CertTree := (.conflictDup 0 2 3 5)
theorem t16832_ok : checkTreeNode 11 72 7 [4,3,0,1,6,5,0,0,0,2] [] [] t16832 = true := by
  decide +kernel
def t16831 : CertTree := (.conflictDup 0 2 2 4)
theorem t16831_ok : checkTreeNode 11 72 7 [4,3,6,1,0,5,0,0,0,2] [] [] t16831 = true := by
  decide +kernel
def t16830 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t16830_ok : checkTreeNode 11 72 7 [4,3,0,1,0,5,0,0,0,2] [6] [] t16830 = true := by
  decide +kernel
def t16829 : CertTree := (.advance 0 2 t36397)
theorem t16829_ok : checkTreeNode 11 72 7 [4,3,0,1,5,0,0,0,0,2] [] [] t16829 = true := by
  dsimp only [t16829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36397_ok]
  decide +kernel
def t5948 : CertTree := (.branch false t16836 [(2,t16837),(4,t16838),(5,t16839),(7,t16840),(8,t16841)])
theorem t5948_ok : checkTreeNode 11 72 6 [4,3,0,1,0,0,5,0,0,2] [] [] t5948 = true := by
  dsimp only [t5948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16836_ok,t16837_ok,t16838_ok,t16839_ok,t16840_ok,t16841_ok]
  decide +kernel
def t5947 : CertTree := (.branch false t16830 [(2,t16831),(4,t16832),(6,t16833),(7,t16834),(8,t16835)])
theorem t5947_ok : checkTreeNode 11 72 6 [4,3,0,1,0,5,0,0,0,2] [] [] t5947 = true := by
  dsimp only [t5947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16830_ok,t16831_ok,t16832_ok,t16833_ok,t16834_ok,t16835_ok]
  decide +kernel
def t5946 : CertTree := (.advance 3 5 t16829)
theorem t5946_ok : checkTreeNode 11 72 6 [4,3,0,1,5,0,0,0,0,2] [] [] t5946 = true := by
  dsimp only [t5946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16829_ok]
  decide +kernel
end Pure11L72
