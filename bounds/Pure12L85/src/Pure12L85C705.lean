import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t183981 : CertTree := (.conflictDup 4 6 8 10)
theorem t183981_ok : checkTreeNode 12 85 13 [4,1,0,3,11,8,10,6,12,7,2] [] [] t183981 = true := by
  decide +kernel
def t183980 : CertTree := (.conflictDup 1 4 6 8)
theorem t183980_ok : checkTreeNode 12 85 13 [4,1,12,3,11,8,10,6,0,7,2] [] [] t183980 = true := by
  decide +kernel
def t183979 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183979_ok : checkTreeNode 12 85 13 [4,1,0,3,11,8,10,6,0,7,2] [12] [] t183979 = true := by
  decide +kernel
def t183978 : CertTree := (.conflictDup 3 6 8 11)
theorem t183978_ok : checkTreeNode 12 85 13 [4,1,0,3,10,8,11,6,12,7,2] [] [] t183978 = true := by
  decide +kernel
def t183977 : CertTree := (.conflictDup 0 3 6 8)
theorem t183977_ok : checkTreeNode 12 85 13 [4,1,12,3,10,8,11,6,0,7,2] [] [] t183977 = true := by
  decide +kernel
def t183976 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183976_ok : checkTreeNode 12 85 13 [4,1,0,3,10,8,11,6,0,7,2] [12] [] t183976 = true := by
  decide +kernel
def t183975 : CertTree := (.conflictDup 5 7 8 11)
theorem t183975_ok : checkTreeNode 12 85 13 [4,1,0,3,11,7,12,6,9,8,2] [] [] t183975 = true := by
  decide +kernel
def t183974 : CertTree := (.conflictDup 0 3 8 10)
theorem t183974_ok : checkTreeNode 12 85 13 [4,1,12,3,11,7,0,6,9,8,2] [] [] t183974 = true := by
  decide +kernel
def t183973 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183973_ok : checkTreeNode 12 85 13 [4,1,0,3,11,7,0,6,9,8,2] [12] [] t183973 = true := by
  decide +kernel
def t154293 : CertTree := (.conflictDup 5 7 8 10)
theorem t154293_ok : checkTreeNode 12 85 12 [4,1,0,3,0,10,8,6,11,7,2] [] [] t154293 = true := by
  decide +kernel
def t154292 : CertTree := (.conflictDup 3 5 6 8)
theorem t154292_ok : checkTreeNode 12 85 12 [4,1,0,3,11,10,8,6,0,7,2] [] [] t154292 = true := by
  decide +kernel
def t154291 : CertTree := (.conflictDup 2 4 6 8)
theorem t154291_ok : checkTreeNode 12 85 12 [4,1,11,3,0,10,8,6,0,7,2] [] [] t154291 = true := by
  decide +kernel
def t154290 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154290_ok : checkTreeNode 12 85 12 [4,1,0,3,0,10,8,6,0,7,2] [11] [] t154290 = true := by
  decide +kernel
def t154289 : CertTree := (.conflictDup 5 7 8 11)
theorem t154289_ok : checkTreeNode 12 85 12 [4,1,0,3,0,8,11,6,10,7,2] [] [] t154289 = true := by
  decide +kernel
def t154288 : CertTree := (.conflictDup 4 6 8 11)
theorem t154288_ok : checkTreeNode 12 85 12 [4,1,0,3,11,8,0,6,10,7,2] [] [] t154288 = true := by
  decide +kernel
def t154287 : CertTree := (.conflictDup 0 4 8 11)
theorem t154287_ok : checkTreeNode 12 85 12 [4,1,11,3,0,8,0,6,10,7,2] [] [] t154287 = true := by
  decide +kernel
def t154286 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154286_ok : checkTreeNode 12 85 12 [4,1,0,3,0,8,0,6,10,7,2] [11] [] t154286 = true := by
  decide +kernel
def t154285 : CertTree := (.conflictDup 5 7 8 10)
theorem t154285_ok : checkTreeNode 12 85 12 [4,1,0,3,0,8,10,6,11,7,2] [] [] t154285 = true := by
  decide +kernel
def t154284 : CertTree := (.branch false t183979 [(2,t183980),(8,t183981)])
theorem t154284_ok : checkTreeNode 12 85 12 [4,1,0,3,11,8,10,6,0,7,2] [] [] t154284 = true := by
  dsimp only [t154284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183979_ok,t183980_ok,t183981_ok]
  decide +kernel
def t154283 : CertTree := (.conflictDup 0 3 6 8)
theorem t154283_ok : checkTreeNode 12 85 12 [4,1,11,3,0,8,10,6,0,7,2] [] [] t154283 = true := by
  decide +kernel
def t154282 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154282_ok : checkTreeNode 12 85 12 [4,1,0,3,0,8,10,6,0,7,2] [11] [] t154282 = true := by
  decide +kernel
def t154281 : CertTree := (.conflictDup 4 6 8 10)
theorem t154281_ok : checkTreeNode 12 85 12 [4,1,0,3,10,8,0,6,11,7,2] [] [] t154281 = true := by
  decide +kernel
def t154280 : CertTree := (.branch false t183976 [(2,t183977),(8,t183978)])
theorem t154280_ok : checkTreeNode 12 85 12 [4,1,0,3,10,8,11,6,0,7,2] [] [] t154280 = true := by
  dsimp only [t154280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183976_ok,t183977_ok,t183978_ok]
  decide +kernel
def t154279 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t154279_ok : checkTreeNode 12 85 12 [4,1,11,3,10,8,0,6,0,7,2] [] [] t154279 = true := by
  decide +kernel
def t154278 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154278_ok : checkTreeNode 12 85 12 [4,1,0,3,10,8,0,6,0,7,2] [11] [] t154278 = true := by
  decide +kernel
def t154277 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t154277_ok : checkTreeNode 12 85 12 [4,1,0,3,0,9,7,6,11,8,2] [] [] t154277 = true := by
  decide +kernel
def t154276 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t154276_ok : checkTreeNode 12 85 12 [4,1,0,3,11,9,7,6,0,8,2] [] [] t154276 = true := by
  decide +kernel
def t154275 : CertTree := (.conflictDup 0 3 5 7)
theorem t154275_ok : checkTreeNode 12 85 12 [4,1,11,3,0,9,7,6,0,8,2] [] [] t154275 = true := by
  decide +kernel
def t154274 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154274_ok : checkTreeNode 12 85 12 [4,1,0,3,0,9,7,6,0,8,2] [11] [] t154274 = true := by
  decide +kernel
def t154273 : CertTree := (.conflictDup 6 8 8 10)
theorem t154273_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,11,6,9,8,2] [] [] t154273 = true := by
  decide +kernel
def t154272 : CertTree := (.branch false t183973 [(2,t183974),(6,t183975)])
theorem t154272_ok : checkTreeNode 12 85 12 [4,1,0,3,11,7,0,6,9,8,2] [] [] t154272 = true := by
  dsimp only [t154272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183973_ok,t183974_ok,t183975_ok]
  decide +kernel
def t154271 : CertTree := (.conflictDup 0 4 8 11)
theorem t154271_ok : checkTreeNode 12 85 12 [4,1,11,3,0,7,0,6,9,8,2] [] [] t154271 = true := by
  decide +kernel
def t154270 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154270_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,0,6,9,8,2] [11] [] t154270 = true := by
  decide +kernel
def t154269 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t154269_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,9,6,11,8,2] [] [] t154269 = true := by
  decide +kernel
def t154268 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t154268_ok : checkTreeNode 12 85 12 [4,1,0,3,11,7,9,6,0,8,2] [] [] t154268 = true := by
  decide +kernel
def t154267 : CertTree := (.conflictDup 1 4 6 8)
theorem t154267_ok : checkTreeNode 12 85 12 [4,1,11,3,0,7,9,6,0,8,2] [] [] t154267 = true := by
  decide +kernel
def t154266 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154266_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,9,6,0,8,2] [11] [] t154266 = true := by
  decide +kernel
def t114428 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t114428_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,8,6,10,7,2] [] [] t114428 = true := by
  decide +kernel
def t114427 : CertTree := (.branch false t154290 [(2,t154291),(4,t154292),(8,t154293)])
theorem t114427_ok : checkTreeNode 12 85 11 [4,1,0,3,0,10,8,6,0,7,2] [] [] t114427 = true := by
  dsimp only [t114427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154290_ok,t154291_ok,t154292_ok,t154293_ok]
  decide +kernel
def t114426 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t114426_ok : checkTreeNode 12 85 11 [4,1,0,3,10,0,8,6,0,7,2] [] [] t114426 = true := by
  decide +kernel
def t114425 : CertTree := (.conflictDup 1 4 6 8)
theorem t114425_ok : checkTreeNode 12 85 11 [4,1,10,3,0,0,8,6,0,7,2] [] [] t114425 = true := by
  decide +kernel
def t114424 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t114424_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,8,6,0,7,2] [10] [] t114424 = true := by
  decide +kernel
def t114423 : CertTree := (.branch false t154286 [(2,t154287),(4,t154288),(6,t154289)])
theorem t114423_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,0,6,10,7,2] [] [] t114423 = true := by
  dsimp only [t114423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154286_ok,t154287_ok,t154288_ok,t154289_ok]
  decide +kernel
def t114422 : CertTree := (.branch false t154282 [(2,t154283),(4,t154284),(8,t154285)])
theorem t114422_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,10,6,0,7,2] [] [] t114422 = true := by
  dsimp only [t114422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154282_ok,t154283_ok,t154284_ok,t154285_ok]
  decide +kernel
def t114421 : CertTree := (.branch false t154278 [(2,t154279),(6,t154280),(8,t154281)])
theorem t114421_ok : checkTreeNode 12 85 11 [4,1,0,3,10,8,0,6,0,7,2] [] [] t114421 = true := by
  dsimp only [t114421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154278_ok,t154279_ok,t154280_ok,t154281_ok]
  decide +kernel
def t114420 : CertTree := (.dual 4 [(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t114420_ok : checkTreeNode 12 85 11 [4,1,10,3,0,8,0,6,0,7,2] [] [] t114420 = true := by
  decide +kernel
def t114419 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114419_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,0,6,0,7,2] [10] [] t114419 = true := by
  decide +kernel
def t114418 : CertTree := (.branch false t154274 [(2,t154275),(4,t154276),(8,t154277)])
theorem t114418_ok : checkTreeNode 12 85 11 [4,1,0,3,0,9,7,6,0,8,2] [] [] t114418 = true := by
  dsimp only [t114418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154274_ok,t154275_ok,t154276_ok,t154277_ok]
  decide +kernel
def t114417 : CertTree := (.conflictDup 5 8 8 11)
theorem t114417_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,7,6,10,9,2] [] [] t114417 = true := by
  decide +kernel
def t114416 : CertTree := (.conflictDup 3 5 6 8)
theorem t114416_ok : checkTreeNode 12 85 11 [4,1,0,3,10,8,7,6,0,9,2] [] [] t114416 = true := by
  decide +kernel
def t114415 : CertTree := (.conflictDup 1 3 9 11)
theorem t114415_ok : checkTreeNode 12 85 11 [4,1,10,3,0,8,7,6,0,9,2] [] [] t114415 = true := by
  decide +kernel
def t114414 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t114414_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,7,6,0,9,2] [10] [] t114414 = true := by
  decide +kernel
def t114413 : CertTree := (.branch false t154270 [(2,t154271),(4,t154272),(6,t154273)])
theorem t114413_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,0,6,9,8,2] [] [] t114413 = true := by
  dsimp only [t114413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154270_ok,t154271_ok,t154272_ok,t154273_ok]
  decide +kernel
def t114412 : CertTree := (.branch false t154266 [(2,t154267),(4,t154268),(8,t154269)])
theorem t114412_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,9,6,0,8,2] [] [] t114412 = true := by
  dsimp only [t114412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154266_ok,t154267_ok,t154268_ok,t154269_ok]
  decide +kernel
def t114411 : CertTree := (.conflictDup 5 7 8 10)
theorem t114411_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,10,6,8,9,2] [] [] t114411 = true := by
  decide +kernel
def t114410 : CertTree := (.conflictDup 4 6 8 10)
theorem t114410_ok : checkTreeNode 12 85 11 [4,1,0,3,10,7,0,6,8,9,2] [] [] t114410 = true := by
  decide +kernel
def t114409 : CertTree := (.conflictDup 1 3 9 11)
theorem t114409_ok : checkTreeNode 12 85 11 [4,1,10,3,0,7,0,6,8,9,2] [] [] t114409 = true := by
  decide +kernel
def t114408 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114408_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,0,6,8,9,2] [10] [] t114408 = true := by
  decide +kernel
def t114407 : CertTree := (.conflictDup 5 8 8 11)
theorem t114407_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,8,6,10,9,2] [] [] t114407 = true := by
  decide +kernel
def t114406 : CertTree := (.dual 23 [(1,p 0x172d2816938b4984a4a34618830c2),(1,p 0xb96940b49c4a4c34618828c2)] [])
theorem t114406_ok : checkTreeNode 12 85 11 [4,1,0,3,10,7,8,6,0,9,2] [] [] t114406 = true := by
  decide +kernel
def t114405 : CertTree := (.conflictDup 1 3 9 11)
theorem t114405_ok : checkTreeNode 12 85 11 [4,1,10,3,0,7,8,6,0,9,2] [] [] t114405 = true := by
  decide +kernel
def t114404 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t114404_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,8,6,0,9,2] [10] [] t114404 = true := by
  decide +kernel
def t75305 : CertTree := (.branch false t114424 [(2,t114425),(4,t114426),(5,t114427),(8,t114428)])
theorem t75305_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,8,6,0,7,2] [] [] t75305 = true := by
  dsimp only [t75305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114424_ok,t114425_ok,t114426_ok,t114427_ok,t114428_ok]
  decide +kernel
def t75304 : CertTree := (.branch false t114419 [(2,t114420),(4,t114421),(6,t114422),(8,t114423)])
theorem t75304_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,0,6,0,7,2] [] [] t75304 = true := by
  dsimp only [t75304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114419_ok,t114420_ok,t114421_ok,t114422_ok,t114423_ok]
  decide +kernel
def t75303 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t75303_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,7,6,9,8,2] [] [] t75303 = true := by
  decide +kernel
def t75302 : CertTree := (.advance 9 11 t114418)
theorem t75302_ok : checkTreeNode 12 85 10 [4,1,0,3,0,9,7,6,0,8,2] [] [] t75302 = true := by
  dsimp only [t75302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114418_ok]
  decide +kernel
def t75301 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t75301_ok : checkTreeNode 12 85 10 [4,1,0,3,9,0,7,6,0,8,2] [] [] t75301 = true := by
  decide +kernel
def t75300 : CertTree := (.conflictDup 1 3 9 11)
theorem t75300_ok : checkTreeNode 12 85 10 [4,1,9,3,0,0,7,6,0,8,2] [] [] t75300 = true := by
  decide +kernel
def t75299 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t75299_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,7,6,0,8,2] [9] [] t75299 = true := by
  decide +kernel
def t75298 : CertTree := (.branch false t114414 [(2,t114415),(4,t114416),(8,t114417)])
theorem t75298_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,7,6,0,9,2] [] [] t75298 = true := by
  dsimp only [t75298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114414_ok,t114415_ok,t114416_ok,t114417_ok]
  decide +kernel
def t75297 : CertTree := (.conflictDup 5 7 7 9)
theorem t75297_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,7,6,9,0,2] [] [] t75297 = true := by
  decide +kernel
def t75296 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t75296_ok : checkTreeNode 12 85 10 [4,1,0,3,9,8,7,6,0,0,2] [] [] t75296 = true := by
  decide +kernel
def t75295 : CertTree := (.conflictDup 1 4 6 8)
theorem t75295_ok : checkTreeNode 12 85 10 [4,1,9,3,0,8,7,6,0,0,2] [] [] t75295 = true := by
  decide +kernel
def t75294 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75294_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,7,6,0,0,2] [9] [] t75294 = true := by
  decide +kernel
def t75293 : CertTree := (.advance 9 11 t114413)
theorem t75293_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,0,6,9,8,2] [] [] t75293 = true := by
  dsimp only [t75293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114413_ok]
  decide +kernel
def t75292 : CertTree := (.advance 9 11 t114412)
theorem t75292_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,9,6,0,8,2] [] [] t75292 = true := by
  dsimp only [t75292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114412_ok]
  decide +kernel
def t75291 : CertTree := (.dual 9997 [(833,p 0x5cb4a0b92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t75291_ok : checkTreeNode 12 85 10 [4,1,0,3,9,7,0,6,0,8,2] [] [] t75291 = true := by
  decide +kernel
def t75290 : CertTree := (.conflictDup 1 3 9 11)
theorem t75290_ok : checkTreeNode 12 85 10 [4,1,9,3,0,7,0,6,0,8,2] [] [] t75290 = true := by
  decide +kernel
def t75289 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t75289_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,0,6,0,8,2] [9] [] t75289 = true := by
  decide +kernel
def t75288 : CertTree := (.branch false t114408 [(2,t114409),(4,t114410),(6,t114411)])
theorem t75288_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,0,6,8,9,2] [] [] t75288 = true := by
  dsimp only [t75288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114408_ok,t114409_ok,t114410_ok,t114411_ok]
  decide +kernel
def t75287 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75287_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,9,6,8,0,2] [] [] t75287 = true := by
  decide +kernel
def t75286 : CertTree := (.dual 10002 [(526,p 0xb96a48b520b92730839441c834618828c2),(527,p 0xb96a48b520990730739439c82c518820c2)] [])
theorem t75286_ok : checkTreeNode 12 85 10 [4,1,0,3,9,7,0,6,8,0,2] [] [] t75286 = true := by
  decide +kernel
def t75285 : CertTree := (.conflictDup 0 3 7 9)
theorem t75285_ok : checkTreeNode 12 85 10 [4,1,9,3,0,7,0,6,8,0,2] [] [] t75285 = true := by
  decide +kernel
def t75284 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t75284_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,0,6,8,0,2] [9] [] t75284 = true := by
  decide +kernel
def t75283 : CertTree := (.branch false t114404 [(2,t114405),(4,t114406),(8,t114407)])
theorem t75283_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,8,6,0,9,2] [] [] t75283 = true := by
  dsimp only [t75283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114404_ok,t114405_ok,t114406_ok,t114407_ok]
  decide +kernel
def t75282 : CertTree := (.conflictDup 5 7 7 9)
theorem t75282_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,8,6,9,0,2] [] [] t75282 = true := by
  decide +kernel
def t75281 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t75281_ok : checkTreeNode 12 85 10 [4,1,0,3,9,7,8,6,0,0,2] [] [] t75281 = true := by
  decide +kernel
def t75280 : CertTree := (.conflictDup 0 3 6 8)
theorem t75280_ok : checkTreeNode 12 85 10 [4,1,9,3,0,7,8,6,0,0,2] [] [] t75280 = true := by
  decide +kernel
def t75279 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75279_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,8,6,0,0,2] [9] [] t75279 = true := by
  decide +kernel
def t40477 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t40477_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,0,6,8,7,2] [] [] t40477 = true := by
  decide +kernel
def t40476 : CertTree := (.advance 9 11 t75305)
theorem t40476_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,8,6,0,7,2] [] [] t40476 = true := by
  dsimp only [t40476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75305_ok]
  decide +kernel
def t40475 : CertTree := (.advance 9 11 t75304)
theorem t40475_ok : checkTreeNode 12 85 9 [4,1,0,3,0,8,0,6,0,7,2] [] [] t40475 = true := by
  dsimp only [t40475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75304_ok]
  decide +kernel
def t40474 : CertTree := (.dual 9 [(1,p 0xb96941344731439882c518828c2),(2,p 0x25291e318c)] [])
theorem t40474_ok : checkTreeNode 12 85 9 [4,1,0,3,8,0,0,6,0,7,2] [] [] t40474 = true := by
  decide +kernel
def t40473 : CertTree := (.conflictDup 1 3 9 11)
theorem t40473_ok : checkTreeNode 12 85 9 [4,1,8,3,0,0,0,6,0,7,2] [] [] t40473 = true := by
  decide +kernel
def t40472 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t40472_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,0,6,0,7,2] [8] [] t40472 = true := by
  decide +kernel
def t40471 : CertTree := (.branch false t75299 [(2,t75300),(4,t75301),(5,t75302),(8,t75303)])
theorem t40471_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,7,6,0,8,2] [] [] t40471 = true := by
  dsimp only [t40471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75299_ok,t75300_ok,t75301_ok,t75302_ok,t75303_ok]
  decide +kernel
def t40470 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40470_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,7,6,8,0,2] [] [] t40470 = true := by
  decide +kernel
def t40469 : CertTree := (.branch false t75294 [(2,t75295),(4,t75296),(8,t75297),(9,t75298)])
theorem t40469_ok : checkTreeNode 12 85 9 [4,1,0,3,0,8,7,6,0,0,2] [] [] t40469 = true := by
  dsimp only [t40469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75294_ok,t75295_ok,t75296_ok,t75297_ok,t75298_ok]
  decide +kernel
def t40468 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40468_ok : checkTreeNode 12 85 9 [4,1,0,3,8,0,7,6,0,0,2] [] [] t40468 = true := by
  decide +kernel
def t40467 : CertTree := (.conflictDup 0 3 6 8)
theorem t40467_ok : checkTreeNode 12 85 9 [4,1,8,3,0,0,7,6,0,0,2] [] [] t40467 = true := by
  decide +kernel
def t40466 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t40466_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,7,6,0,0,2] [8] [] t40466 = true := by
  decide +kernel
def t40465 : CertTree := (.branch false t75289 [(2,t75290),(4,t75291),(6,t75292),(8,t75293)])
theorem t40465_ok : checkTreeNode 12 85 9 [4,1,0,3,0,7,0,6,0,8,2] [] [] t40465 = true := by
  dsimp only [t40465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75289_ok,t75290_ok,t75291_ok,t75292_ok,t75293_ok]
  decide +kernel
def t40464 : CertTree := (.branch false t75284 [(2,t75285),(4,t75286),(6,t75287),(9,t75288)])
theorem t40464_ok : checkTreeNode 12 85 9 [4,1,0,3,0,7,0,6,8,0,2] [] [] t40464 = true := by
  dsimp only [t40464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75284_ok,t75285_ok,t75286_ok,t75287_ok,t75288_ok]
  decide +kernel
def t40463 : CertTree := (.branch false t75279 [(2,t75280),(4,t75281),(8,t75282),(9,t75283)])
theorem t40463_ok : checkTreeNode 12 85 9 [4,1,0,3,0,7,8,6,0,0,2] [] [] t40463 = true := by
  dsimp only [t40463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75279_ok,t75280_ok,t75281_ok,t75282_ok,t75283_ok]
  decide +kernel
def t40462 : CertTree := (.dual 10000 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0992730839439c834618830c2),(834,p 0x5c94a439ce),(1250,p 0x2e4a52)] [])
theorem t40462_ok : checkTreeNode 12 85 9 [4,1,0,3,8,7,0,6,0,0,2] [] [] t40462 = true := by
  decide +kernel
def t40461 : CertTree := (.dual 48 [(2,p 0x175cb4a0b9273111ca40c51852882942),(1,p 0x5d72d282641cc3c62902946),(2,p 0x2eb96941120e61e3148),(3,p 0xb9694911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t40461_ok : checkTreeNode 12 85 9 [4,1,8,3,0,7,0,6,0,0,2] [] [] t40461 = true := by
  decide +kernel
def t40460 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t40460_ok : checkTreeNode 12 85 9 [4,1,0,3,0,7,0,6,0,0,2] [8] [] t40460 = true := by
  decide +kernel
def t19886 : CertTree := (.branch false t40472 [(2,t40473),(4,t40474),(5,t40475),(6,t40476),(8,t40477)])
theorem t19886_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,0,6,0,7,2] [] [] t19886 = true := by
  dsimp only [t19886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40472_ok,t40473_ok,t40474_ok,t40475_ok,t40476_ok,t40477_ok]
  decide +kernel
def t19885 : CertTree := (.dual 10003 [(385,p 0x2e5a922d482e9a2414834618828c2),(961,p 0x2e5a922d482689a314824418820c2),(577,p 0x2d4a1e6962948)] [])
theorem t19885_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,0,6,7,0,2] [] [] t19885 = true := by
  decide +kernel
def t19884 : CertTree := (.branch false t40466 [(2,t40467),(4,t40468),(5,t40469),(8,t40470),(9,t40471)])
theorem t19884_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,7,6,0,0,2] [] [] t19884 = true := by
  dsimp only [t19884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40466_ok,t40467_ok,t40468_ok,t40469_ok,t40470_ok,t40471_ok]
  decide +kernel
def t19883 : CertTree := (.branch false t40460 [(2,t40461),(4,t40462),(6,t40463),(8,t40464),(9,t40465)])
theorem t19883_ok : checkTreeNode 12 85 8 [4,1,0,3,0,7,0,6,0,0,2] [] [] t19883 = true := by
  dsimp only [t19883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40460_ok,t40461_ok,t40462_ok,t40463_ok,t40464_ok,t40465_ok]
  decide +kernel
def t19882 : CertTree := (.dual 10001 [(556,p 0x2eb9694174c8314398834518828c2),(555,p 0x2eb96941344731439882c518820c2),(556,p 0x5c94a4318c)] [])
theorem t19882_ok : checkTreeNode 12 85 8 [4,1,0,3,7,0,0,6,0,0,2] [] [] t19882 = true := by
  decide +kernel
def t19881 : CertTree := (.dual 48 [(2,p 0x2eb9694174d11ca40c51852882942),(1,p 0xbae5a504d13c62902946),(2,p 0x5d72d282289e3148),(3,p 0x172d292279a2948),(1,p 0xb52879a294a)] [])
theorem t19881_ok : checkTreeNode 12 85 8 [4,1,7,3,0,0,0,6,0,0,2] [] [] t19881 = true := by
  decide +kernel
def t19880 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t19880_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,0,6,0,0,2] [7] [] t19880 = true := by
  decide +kernel
def t9110 : CertTree := (.branch false t19880 [(2,t19881),(4,t19882),(5,t19883),(6,t19884),(8,t19885),(9,t19886)])
theorem t9110_ok : checkTreeNode 12 85 7 [4,1,0,3,0,0,0,6,0,0,2] [] [] t9110 = true := by
  dsimp only [t9110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19880_ok,t19881_ok,t19882_ok,t19883_ok,t19884_ok,t19885_ok,t19886_ok]
  decide +kernel
end Pure12L85
