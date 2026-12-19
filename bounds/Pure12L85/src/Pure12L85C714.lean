import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207557 : CertTree := (.conflictDup 4 7 7 9)
theorem t207557_ok : checkTreeNode 12 85 15 [4,1,7,0,6,14,3,13,10,9,2] [] [] t207557 = true := by
  decide +kernel
def t207556 : CertTree := (.conflictDup 2 4 8 11)
theorem t207556_ok : checkTreeNode 12 85 15 [4,1,7,14,6,0,3,13,10,9,2] [] [] t207556 = true := by
  decide +kernel
def t207555 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207555_ok : checkTreeNode 12 85 15 [4,1,7,0,6,0,3,13,10,9,2] [14] [] t207555 = true := by
  decide +kernel
def t200624 : CertTree := (.conflictDup 3 5 6 9)
theorem t200624_ok : checkTreeNode 12 85 14 [4,1,0,11,12,6,3,13,7,8,2] [] [] t200624 = true := by
  decide +kernel
def t200623 : CertTree := (.conflictDup 0 3 4 6)
theorem t200623_ok : checkTreeNode 12 85 14 [4,1,13,11,12,6,3,0,7,8,2] [] [] t200623 = true := by
  decide +kernel
def t200622 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200622_ok : checkTreeNode 12 85 14 [4,1,0,11,12,6,3,0,7,8,2] [13] [] t200622 = true := by
  decide +kernel
def t200621 : CertTree := (.conflictDup 3 5 6 8)
theorem t200621_ok : checkTreeNode 12 85 14 [4,1,0,10,6,8,3,13,12,7,2] [] [] t200621 = true := by
  decide +kernel
def t200620 : CertTree := (.conflictDup 1 3 4 6)
theorem t200620_ok : checkTreeNode 12 85 14 [4,1,13,10,6,8,3,0,12,7,2] [] [] t200620 = true := by
  decide +kernel
def t200619 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200619_ok : checkTreeNode 12 85 14 [4,1,0,10,6,8,3,0,12,7,2] [13] [] t200619 = true := by
  decide +kernel
def t200618 : CertTree := (.branch false t207555 [(3,t207556),(5,t207557)])
theorem t200618_ok : checkTreeNode 12 85 14 [4,1,7,0,6,0,3,13,10,9,2] [] [] t200618 = true := by
  dsimp only [t200618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207555_ok,t207556_ok,t207557_ok]
  decide +kernel
def t200617 : CertTree := (.conflictDup 4 6 8 10)
theorem t200617_ok : checkTreeNode 12 85 14 [4,1,7,0,6,13,3,0,10,9,2] [] [] t200617 = true := by
  decide +kernel
def t200616 : CertTree := (.conflictDup 1 4 8 11)
theorem t200616_ok : checkTreeNode 12 85 14 [4,1,7,13,6,0,3,0,10,9,2] [] [] t200616 = true := by
  decide +kernel
def t200615 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t200615_ok : checkTreeNode 12 85 14 [4,1,7,0,6,0,3,0,10,9,2] [13] [] t200615 = true := by
  decide +kernel
def t184471 : CertTree := (.conflictDup 6 8 8 10)
theorem t184471_ok : checkTreeNode 12 85 13 [4,1,0,11,0,6,3,12,7,8,2] [] [] t184471 = true := by
  decide +kernel
def t184470 : CertTree := (.branch false t200622 [(2,t200623),(7,t200624)])
theorem t184470_ok : checkTreeNode 12 85 13 [4,1,0,11,12,6,3,0,7,8,2] [] [] t184470 = true := by
  dsimp only [t184470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200622_ok,t200623_ok,t200624_ok]
  decide +kernel
def t184469 : CertTree := (.conflictDup 0 3 8 11)
theorem t184469_ok : checkTreeNode 12 85 13 [4,1,12,11,0,6,3,0,7,8,2] [] [] t184469 = true := by
  decide +kernel
def t184468 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184468_ok : checkTreeNode 12 85 13 [4,1,0,11,0,6,3,0,7,8,2] [12] [] t184468 = true := by
  decide +kernel
def t184467 : CertTree := (.conflictDup 5 8 8 11)
theorem t184467_ok : checkTreeNode 12 85 13 [4,1,0,7,0,6,3,12,11,8,2] [] [] t184467 = true := by
  decide +kernel
def t184466 : CertTree := (.conflictDup 4 7 8 11)
theorem t184466_ok : checkTreeNode 12 85 13 [4,1,0,7,12,6,3,0,11,8,2] [] [] t184466 = true := by
  decide +kernel
def t184465 : CertTree := (.conflictDup 2 4 8 10)
theorem t184465_ok : checkTreeNode 12 85 13 [4,1,12,7,0,6,3,0,11,8,2] [] [] t184465 = true := by
  decide +kernel
def t184464 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184464_ok : checkTreeNode 12 85 13 [4,1,0,7,0,6,3,0,11,8,2] [12] [] t184464 = true := by
  decide +kernel
def t184463 : CertTree := (.conflictDup 5 8 8 10)
theorem t184463_ok : checkTreeNode 12 85 13 [4,1,0,7,0,6,3,11,12,8,2] [] [] t184463 = true := by
  decide +kernel
def t184462 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t184462_ok : checkTreeNode 12 85 13 [4,1,0,7,12,6,3,11,0,8,2] [] [] t184462 = true := by
  decide +kernel
def t184461 : CertTree := (.conflictDup 1 4 5 8)
theorem t184461_ok : checkTreeNode 12 85 13 [4,1,12,7,0,6,3,11,0,8,2] [] [] t184461 = true := by
  decide +kernel
def t184460 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t184460_ok : checkTreeNode 12 85 13 [4,1,0,7,0,6,3,11,0,8,2] [12] [] t184460 = true := by
  decide +kernel
def t184459 : CertTree := (.conflictDup 5 8 8 11)
theorem t184459_ok : checkTreeNode 12 85 13 [4,1,0,0,6,10,3,8,12,7,2] [] [] t184459 = true := by
  decide +kernel
def t184458 : CertTree := (.dual 9999 [(952,p 0xb96940b49c4a4c2c518828c2),(477,p 0x4a521c318818c2)] [])
theorem t184458_ok : checkTreeNode 12 85 13 [4,1,0,12,6,10,3,8,0,7,2] [] [] t184458 = true := by
  decide +kernel
def t184457 : CertTree := (.conflictDup 1 3 5 7)
theorem t184457_ok : checkTreeNode 12 85 13 [4,1,12,0,6,10,3,8,0,7,2] [] [] t184457 = true := by
  decide +kernel
def t184456 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184456_ok : checkTreeNode 12 85 13 [4,1,0,0,6,10,3,8,0,7,2] [12] [] t184456 = true := by
  decide +kernel
def t184455 : CertTree := (.branch false t200619 [(2,t200620),(7,t200621)])
theorem t184455_ok : checkTreeNode 12 85 13 [4,1,0,10,6,8,3,0,12,7,2] [] [] t184455 = true := by
  dsimp only [t184455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200619_ok,t200620_ok,t200621_ok]
  decide +kernel
def t184454 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t184454_ok : checkTreeNode 12 85 13 [4,1,0,10,6,8,3,12,0,7,2] [] [] t184454 = true := by
  decide +kernel
def t184453 : CertTree := (.conflictDup 0 3 4 7)
theorem t184453_ok : checkTreeNode 12 85 13 [4,1,12,10,6,8,3,0,0,7,2] [] [] t184453 = true := by
  decide +kernel
def t184452 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t184452_ok : checkTreeNode 12 85 13 [4,1,0,10,6,8,3,0,0,7,2] [12] [] t184452 = true := by
  decide +kernel
def t184451 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t184451_ok : checkTreeNode 12 85 13 [4,1,0,8,6,10,3,12,11,7,2] [] [] t184451 = true := by
  decide +kernel
def t184450 : CertTree := (.conflictDup 2 4 8 11)
theorem t184450_ok : checkTreeNode 12 85 13 [4,1,12,8,6,10,3,0,11,7,2] [] [] t184450 = true := by
  decide +kernel
def t184449 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184449_ok : checkTreeNode 12 85 13 [4,1,0,8,6,10,3,0,11,7,2] [12] [] t184449 = true := by
  decide +kernel
def t184448 : CertTree := (.branch false t200615 [(3,t200616),(5,t200617),(7,t200618)])
theorem t184448_ok : checkTreeNode 12 85 13 [4,1,7,0,6,0,3,0,10,9,2] [] [] t184448 = true := by
  dsimp only [t184448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200615_ok,t200616_ok,t200617_ok,t200618_ok]
  decide +kernel
def t154994 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t154994_ok : checkTreeNode 12 85 12 [4,1,0,0,0,6,3,11,7,8,2] [] [] t154994 = true := by
  decide +kernel
def t154993 : CertTree := (.conflictDup 4 6 8 11)
theorem t154993_ok : checkTreeNode 12 85 12 [4,1,0,0,11,6,3,0,7,8,2] [] [] t154993 = true := by
  decide +kernel
def t154992 : CertTree := (.branch false t184468 [(2,t184469),(4,t184470),(7,t184471)])
theorem t154992_ok : checkTreeNode 12 85 12 [4,1,0,11,0,6,3,0,7,8,2] [] [] t154992 = true := by
  dsimp only [t154992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184468_ok,t184469_ok,t184470_ok,t184471_ok]
  decide +kernel
def t154991 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t154991_ok : checkTreeNode 12 85 12 [4,1,11,0,0,6,3,0,7,8,2] [] [] t154991 = true := by
  decide +kernel
def t154990 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t154990_ok : checkTreeNode 12 85 12 [4,1,0,0,0,6,3,0,7,8,2] [11] [] t154990 = true := by
  decide +kernel
def t154989 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t154989_ok : checkTreeNode 12 85 12 [4,1,0,8,0,6,3,11,7,10,2] [] [] t154989 = true := by
  decide +kernel
def t154988 : CertTree := (.conflictDup 3 5 8 11)
theorem t154988_ok : checkTreeNode 12 85 12 [4,1,0,8,11,6,3,0,7,10,2] [] [] t154988 = true := by
  decide +kernel
def t154987 : CertTree := (.conflictDup 1 3 9 11)
theorem t154987_ok : checkTreeNode 12 85 12 [4,1,11,8,0,6,3,0,7,10,2] [] [] t154987 = true := by
  decide +kernel
def t154986 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154986_ok : checkTreeNode 12 85 12 [4,1,0,8,0,6,3,0,7,10,2] [11] [] t154986 = true := by
  decide +kernel
def t154985 : CertTree := (.branch false t184464 [(2,t184465),(4,t184466),(7,t184467)])
theorem t154985_ok : checkTreeNode 12 85 12 [4,1,0,7,0,6,3,0,11,8,2] [] [] t154985 = true := by
  dsimp only [t154985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184464_ok,t184465_ok,t184466_ok,t184467_ok]
  decide +kernel
def t154984 : CertTree := (.branch false t184460 [(2,t184461),(4,t184462),(8,t184463)])
theorem t154984_ok : checkTreeNode 12 85 12 [4,1,0,7,0,6,3,11,0,8,2] [] [] t154984 = true := by
  dsimp only [t154984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184460_ok,t184461_ok,t184462_ok,t184463_ok]
  decide +kernel
def t154983 : CertTree := (.dual 15 [(1,p 0x5d72d0716830941442083c718838c2)] [])
theorem t154983_ok : checkTreeNode 12 85 12 [4,1,0,7,11,6,3,0,0,8,2] [] [] t154983 = true := by
  decide +kernel
def t154982 : CertTree := (.dual 5 [(1,p 0xba2420e21061e3148),(2,p 0x264210)] [])
theorem t154982_ok : checkTreeNode 12 85 12 [4,1,11,7,0,6,3,0,0,8,2] [] [] t154982 = true := by
  decide +kernel
def t154981 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154981_ok : checkTreeNode 12 85 12 [4,1,0,7,0,6,3,0,0,8,2] [11] [] t154981 = true := by
  decide +kernel
def t154980 : CertTree := (.conflictDup 4 7 7 9)
theorem t154980_ok : checkTreeNode 12 85 12 [4,1,0,0,6,10,3,11,8,7,2] [] [] t154980 = true := by
  decide +kernel
def t154979 : CertTree := (.conflictDup 3 5 8 11)
theorem t154979_ok : checkTreeNode 12 85 12 [4,1,0,11,6,10,3,0,8,7,2] [] [] t154979 = true := by
  decide +kernel
def t154978 : CertTree := (.conflictDup 0 3 4 6)
theorem t154978_ok : checkTreeNode 12 85 12 [4,1,11,0,6,10,3,0,8,7,2] [] [] t154978 = true := by
  decide +kernel
def t154977 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t154977_ok : checkTreeNode 12 85 12 [4,1,0,0,6,10,3,0,8,7,2] [11] [] t154977 = true := by
  decide +kernel
def t154976 : CertTree := (.dual 10000 [(556,p 0x4c931439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t154976_ok : checkTreeNode 12 85 12 [4,1,0,10,6,0,3,11,8,7,2] [] [] t154976 = true := by
  decide +kernel
def t154975 : CertTree := (.conflictDup 4 6 8 11)
theorem t154975_ok : checkTreeNode 12 85 12 [4,1,0,10,6,11,3,0,8,7,2] [] [] t154975 = true := by
  decide +kernel
def t154974 : CertTree := (.conflictDup 0 3 3 5)
theorem t154974_ok : checkTreeNode 12 85 12 [4,1,11,10,6,0,3,0,8,7,2] [] [] t154974 = true := by
  decide +kernel
def t154973 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154973_ok : checkTreeNode 12 85 12 [4,1,0,10,6,0,3,0,8,7,2] [11] [] t154973 = true := by
  decide +kernel
def t154972 : CertTree := (.branch false t184456 [(2,t184457),(3,t184458),(8,t184459)])
theorem t154972_ok : checkTreeNode 12 85 12 [4,1,0,0,6,10,3,8,0,7,2] [] [] t154972 = true := by
  dsimp only [t154972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184456_ok,t184457_ok,t184458_ok,t184459_ok]
  decide +kernel
def t154971 : CertTree := (.branch false t184452 [(2,t184453),(7,t184454),(8,t184455)])
theorem t154971_ok : checkTreeNode 12 85 12 [4,1,0,10,6,8,3,0,0,7,2] [] [] t154971 = true := by
  dsimp only [t154971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184452_ok,t184453_ok,t184454_ok,t184455_ok]
  decide +kernel
def t154970 : CertTree := (.conflictDup 3 5 6 8)
theorem t154970_ok : checkTreeNode 12 85 12 [4,1,0,8,6,0,3,11,10,7,2] [] [] t154970 = true := by
  decide +kernel
def t154969 : CertTree := (.conflictDup 4 6 8 10)
theorem t154969_ok : checkTreeNode 12 85 12 [4,1,0,8,6,11,3,0,10,7,2] [] [] t154969 = true := by
  decide +kernel
def t154968 : CertTree := (.conflictDup 2 4 8 11)
theorem t154968_ok : checkTreeNode 12 85 12 [4,1,11,8,6,0,3,0,10,7,2] [] [] t154968 = true := by
  decide +kernel
def t154967 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154967_ok : checkTreeNode 12 85 12 [4,1,0,8,6,0,3,0,10,7,2] [11] [] t154967 = true := by
  decide +kernel
def t154966 : CertTree := (.branch false t184449 [(2,t184450),(7,t184451)])
theorem t154966_ok : checkTreeNode 12 85 12 [4,1,0,8,6,10,3,0,11,7,2] [] [] t154966 = true := by
  dsimp only [t154966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184449_ok,t184450_ok,t184451_ok]
  decide +kernel
def t154965 : CertTree := (.conflictDup 3 5 6 8)
theorem t154965_ok : checkTreeNode 12 85 12 [4,1,0,8,6,10,3,11,0,7,2] [] [] t154965 = true := by
  decide +kernel
def t154964 : CertTree := (.conflictDup 2 4 4 7)
theorem t154964_ok : checkTreeNode 12 85 12 [4,1,11,8,6,10,3,0,0,7,2] [] [] t154964 = true := by
  decide +kernel
def t154963 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t154963_ok : checkTreeNode 12 85 12 [4,1,0,8,6,10,3,0,0,7,2] [11] [] t154963 = true := by
  decide +kernel
def t154962 : CertTree := (.dual 10000 [(556,p 0x4c931439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t154962_ok : checkTreeNode 12 85 12 [4,1,0,7,6,0,3,11,9,8,2] [] [] t154962 = true := by
  decide +kernel
def t154961 : CertTree := (.conflictDup 4 6 8 10)
theorem t154961_ok : checkTreeNode 12 85 12 [4,1,0,7,6,11,3,0,9,8,2] [] [] t154961 = true := by
  decide +kernel
def t154960 : CertTree := (.conflictDup 1 4 8 11)
theorem t154960_ok : checkTreeNode 12 85 12 [4,1,11,7,6,0,3,0,9,8,2] [] [] t154960 = true := by
  decide +kernel
def t154959 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154959_ok : checkTreeNode 12 85 12 [4,1,0,7,6,0,3,0,9,8,2] [11] [] t154959 = true := by
  decide +kernel
def t154958 : CertTree := (.advance 0 3 t184448)
theorem t154958_ok : checkTreeNode 12 85 12 [4,1,7,0,6,0,3,0,10,9,2] [] [] t154958 = true := by
  dsimp only [t154958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184448_ok]
  decide +kernel
def t114967 : CertTree := (.branch false t154990 [(2,t154991),(3,t154992),(4,t154993),(7,t154994)])
theorem t114967_ok : checkTreeNode 12 85 11 [4,1,0,0,0,6,3,0,7,8,2] [] [] t114967 = true := by
  dsimp only [t114967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154990_ok,t154991_ok,t154992_ok,t154993_ok,t154994_ok]
  decide +kernel
def t114966 : CertTree := (.branch false t154986 [(2,t154987),(4,t154988),(7,t154989)])
theorem t114966_ok : checkTreeNode 12 85 11 [4,1,0,8,0,6,3,0,7,10,2] [] [] t114966 = true := by
  dsimp only [t114966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154986_ok,t154987_ok,t154988_ok,t154989_ok]
  decide +kernel
def t114965 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t114965_ok : checkTreeNode 12 85 11 [4,1,0,8,0,6,3,10,7,0,2] [] [] t114965 = true := by
  decide +kernel
def t114964 : CertTree := (.dual 10006 [(541,p 0xb96a4972d071683094144a083c718838c2),(270,p 0x2e5a924c941c420c2c418820c2)] [])
theorem t114964_ok : checkTreeNode 12 85 11 [4,1,0,8,10,6,3,0,7,0,2] [] [] t114964 = true := by
  decide +kernel
def t114963 : CertTree := (.dual 16 [(2,p 0x172d49264a0e21061e3148),(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a488420314a)] [])
theorem t114963_ok : checkTreeNode 12 85 11 [4,1,10,8,0,6,3,0,7,0,2] [] [] t114963 = true := by
  decide +kernel
def t114962 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t114962_ok : checkTreeNode 12 85 11 [4,1,0,8,0,6,3,0,7,0,2] [10] [] t114962 = true := by
  decide +kernel
def t114961 : CertTree := (.branch false t154981 [(2,t154982),(4,t154983),(7,t154984),(8,t154985)])
theorem t114961_ok : checkTreeNode 12 85 11 [4,1,0,7,0,6,3,0,0,8,2] [] [] t114961 = true := by
  dsimp only [t114961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154981_ok,t154982_ok,t154983_ok,t154984_ok,t154985_ok]
  decide +kernel
def t114960 : CertTree := (.dual 10000 [(417,p 0x992628f2c518828c2),(416,p 0x890628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t114960_ok : checkTreeNode 12 85 11 [4,1,0,0,6,0,3,10,8,7,2] [] [] t114960 = true := by
  decide +kernel
def t114959 : CertTree := (.branch false t154977 [(2,t154978),(3,t154979),(7,t154980)])
theorem t114959_ok : checkTreeNode 12 85 11 [4,1,0,0,6,10,3,0,8,7,2] [] [] t114959 = true := by
  dsimp only [t114959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154977_ok,t154978_ok,t154979_ok,t154980_ok]
  decide +kernel
def t114958 : CertTree := (.branch false t154973 [(2,t154974),(5,t154975),(7,t154976)])
theorem t114958_ok : checkTreeNode 12 85 11 [4,1,0,10,6,0,3,0,8,7,2] [] [] t114958 = true := by
  dsimp only [t114958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154973_ok,t154974_ok,t154975_ok,t154976_ok]
  decide +kernel
def t114957 : CertTree := (.conflictDup 0 3 8 10)
theorem t114957_ok : checkTreeNode 12 85 11 [4,1,10,0,6,0,3,0,8,7,2] [] [] t114957 = true := by
  decide +kernel
def t114956 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t114956_ok : checkTreeNode 12 85 11 [4,1,0,0,6,0,3,0,8,7,2] [10] [] t114956 = true := by
  decide +kernel
def t114955 : CertTree := (.dual 10000 [(417,p 0x992628f2c518828c2),(416,p 0x890628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t114955_ok : checkTreeNode 12 85 11 [4,1,0,0,6,0,3,8,10,7,2] [] [] t114955 = true := by
  decide +kernel
def t114954 : CertTree := (.advance 6 8 t154972)
theorem t114954_ok : checkTreeNode 12 85 11 [4,1,0,0,6,10,3,8,0,7,2] [] [] t114954 = true := by
  dsimp only [t114954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154972_ok]
  decide +kernel
def t114953 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t114953_ok : checkTreeNode 12 85 11 [4,1,0,10,6,0,3,8,0,7,2] [] [] t114953 = true := by
  decide +kernel
def t114952 : CertTree := (.conflictDup 1 3 6 8)
theorem t114952_ok : checkTreeNode 12 85 11 [4,1,10,0,6,0,3,8,0,7,2] [] [] t114952 = true := by
  decide +kernel
def t114951 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t114951_ok : checkTreeNode 12 85 11 [4,1,0,0,6,0,3,8,0,7,2] [10] [] t114951 = true := by
  decide +kernel
def t114950 : CertTree := (.conflictDup 4 7 8 10)
theorem t114950_ok : checkTreeNode 12 85 11 [4,1,0,0,6,8,3,0,10,7,2] [] [] t114950 = true := by
  decide +kernel
def t114949 : CertTree := (.dual 5 [(1,p 0x16948b1c318818c2),(1,p 0x94a458e18c4),(1,p 0x94a42108)] [])
theorem t114949_ok : checkTreeNode 12 85 11 [4,1,0,0,6,8,3,10,0,7,2] [] [] t114949 = true := by
  decide +kernel
def t114948 : CertTree := (.advance 5 7 t154971)
theorem t114948_ok : checkTreeNode 12 85 11 [4,1,0,10,6,8,3,0,0,7,2] [] [] t114948 = true := by
  dsimp only [t114948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154971_ok]
  decide +kernel
def t114947 : CertTree := (.conflictDup 1 3 5 7)
theorem t114947_ok : checkTreeNode 12 85 11 [4,1,10,0,6,8,3,0,0,7,2] [] [] t114947 = true := by
  decide +kernel
def t114946 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t114946_ok : checkTreeNode 12 85 11 [4,1,0,0,6,8,3,0,0,7,2] [10] [] t114946 = true := by
  decide +kernel
def t114945 : CertTree := (.branch false t154967 [(2,t154968),(5,t154969),(7,t154970)])
theorem t114945_ok : checkTreeNode 12 85 11 [4,1,0,8,6,0,3,0,10,7,2] [] [] t114945 = true := by
  dsimp only [t114945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154967_ok,t154968_ok,t154969_ok,t154970_ok]
  decide +kernel
def t114944 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t114944_ok : checkTreeNode 12 85 11 [4,1,0,8,6,0,3,10,0,7,2] [] [] t114944 = true := by
  decide +kernel
def t114943 : CertTree := (.branch false t154963 [(2,t154964),(7,t154965),(8,t154966)])
theorem t114943_ok : checkTreeNode 12 85 11 [4,1,0,8,6,10,3,0,0,7,2] [] [] t114943 = true := by
  dsimp only [t114943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154963_ok,t154964_ok,t154965_ok,t154966_ok]
  decide +kernel
def t114942 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t114942_ok : checkTreeNode 12 85 11 [4,1,10,8,6,0,3,0,0,7,2] [] [] t114942 = true := by
  decide +kernel
def t114941 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t114941_ok : checkTreeNode 12 85 11 [4,1,0,8,6,0,3,0,0,7,2] [10] [] t114941 = true := by
  decide +kernel
def t114940 : CertTree := (.dual 10000 [(556,p 0x44831439882c518828c2),(555,p 0x44731439882c518828c2),(1667,p 0x318c)] [])
theorem t114940_ok : checkTreeNode 12 85 11 [4,1,0,8,6,0,3,10,7,9,2] [] [] t114940 = true := by
  decide +kernel
def t114939 : CertTree := (.conflictDup 4 6 8 10)
theorem t114939_ok : checkTreeNode 12 85 11 [4,1,0,8,6,10,3,0,7,9,2] [] [] t114939 = true := by
  decide +kernel
def t114938 : CertTree := (.conflictDup 1 3 9 11)
theorem t114938_ok : checkTreeNode 12 85 11 [4,1,10,8,6,0,3,0,7,9,2] [] [] t114938 = true := by
  decide +kernel
def t114937 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t114937_ok : checkTreeNode 12 85 11 [4,1,0,8,6,0,3,0,7,9,2] [10] [] t114937 = true := by
  decide +kernel
def t114936 : CertTree := (.branch false t154959 [(2,t154960),(5,t154961),(7,t154962)])
theorem t114936_ok : checkTreeNode 12 85 11 [4,1,0,7,6,0,3,0,9,8,2] [] [] t114936 = true := by
  dsimp only [t114936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154959_ok,t154960_ok,t154961_ok,t154962_ok]
  decide +kernel
def t114935 : CertTree := (.conflictDup 3 5 6 8)
theorem t114935_ok : checkTreeNode 12 85 11 [4,1,0,7,6,0,3,10,8,9,2] [] [] t114935 = true := by
  decide +kernel
def t114934 : CertTree := (.conflictDup 4 7 8 11)
theorem t114934_ok : checkTreeNode 12 85 11 [4,1,0,7,6,10,3,0,8,9,2] [] [] t114934 = true := by
  decide +kernel
def t114933 : CertTree := (.conflictDup 1 3 9 11)
theorem t114933_ok : checkTreeNode 12 85 11 [4,1,10,7,6,0,3,0,8,9,2] [] [] t114933 = true := by
  decide +kernel
def t114932 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t114932_ok : checkTreeNode 12 85 11 [4,1,0,7,6,0,3,0,8,9,2] [10] [] t114932 = true := by
  decide +kernel
def t114931 : CertTree := (.advance 9 11 t154958)
theorem t114931_ok : checkTreeNode 12 85 11 [4,1,7,0,6,0,3,0,10,9,2] [] [] t114931 = true := by
  dsimp only [t114931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154958_ok]
  decide +kernel
def t114930 : CertTree := (.dual 9 [(1,p 0x5cb4a04a4e44831468a41852082902),(2,p 0x94a4318c)] [])
theorem t114930_ok : checkTreeNode 12 85 11 [4,1,7,0,6,0,3,10,0,9,2] [] [] t114930 = true := by
  decide +kernel
def t114929 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t114929_ok : checkTreeNode 12 85 11 [4,1,7,0,6,10,3,0,0,9,2] [] [] t114929 = true := by
  decide +kernel
def t114928 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t114928_ok : checkTreeNode 12 85 11 [4,1,7,10,6,0,3,0,0,9,2] [] [] t114928 = true := by
  decide +kernel
def t114927 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t114927_ok : checkTreeNode 12 85 11 [4,1,7,0,6,0,3,0,0,9,2] [10] [] t114927 = true := by
  decide +kernel
def t75763 : CertTree := (.advance 9 11 t114967)
theorem t75763_ok : checkTreeNode 12 85 10 [4,1,0,0,0,6,3,0,7,8,2] [] [] t75763 = true := by
  dsimp only [t75763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114967_ok]
  decide +kernel
def t75762 : CertTree := (.branch false t114962 [(2,t114963),(4,t114964),(7,t114965),(9,t114966)])
theorem t75762_ok : checkTreeNode 12 85 10 [4,1,0,8,0,6,3,0,7,0,2] [] [] t75762 = true := by
  dsimp only [t75762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114962_ok,t114963_ok,t114964_ok,t114965_ok,t114966_ok]
  decide +kernel
def t75761 : CertTree := (.advance 9 11 t114961)
theorem t75761_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,3,0,0,8,2] [] [] t75761 = true := by
  dsimp only [t75761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114961_ok]
  decide +kernel
def t75760 : CertTree := (.branch false t114956 [(2,t114957),(3,t114958),(5,t114959),(7,t114960)])
theorem t75760_ok : checkTreeNode 12 85 10 [4,1,0,0,6,0,3,0,8,7,2] [] [] t75760 = true := by
  dsimp only [t75760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114956_ok,t114957_ok,t114958_ok,t114959_ok,t114960_ok]
  decide +kernel
def t75759 : CertTree := (.branch false t114951 [(2,t114952),(3,t114953),(5,t114954),(8,t114955)])
theorem t75759_ok : checkTreeNode 12 85 10 [4,1,0,0,6,0,3,8,0,7,2] [] [] t75759 = true := by
  dsimp only [t75759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114951_ok,t114952_ok,t114953_ok,t114954_ok,t114955_ok]
  decide +kernel
def t75758 : CertTree := (.branch false t114946 [(2,t114947),(3,t114948),(7,t114949),(8,t114950)])
theorem t75758_ok : checkTreeNode 12 85 10 [4,1,0,0,6,8,3,0,0,7,2] [] [] t75758 = true := by
  dsimp only [t75758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114946_ok,t114947_ok,t114948_ok,t114949_ok,t114950_ok]
  decide +kernel
def t75757 : CertTree := (.branch false t114941 [(2,t114942),(5,t114943),(7,t114944),(8,t114945)])
theorem t75757_ok : checkTreeNode 12 85 10 [4,1,0,8,6,0,3,0,0,7,2] [] [] t75757 = true := by
  dsimp only [t75757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114941_ok,t114942_ok,t114943_ok,t114944_ok,t114945_ok]
  decide +kernel
def t75756 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75756_ok : checkTreeNode 12 85 10 [4,1,0,0,6,0,3,9,7,8,2] [] [] t75756 = true := by
  decide +kernel
def t75755 : CertTree := (.conflictDup 4 6 8 10)
theorem t75755_ok : checkTreeNode 12 85 10 [4,1,0,0,6,9,3,0,7,8,2] [] [] t75755 = true := by
  decide +kernel
def t75754 : CertTree := (.conflictDup 3 5 8 10)
theorem t75754_ok : checkTreeNode 12 85 10 [4,1,0,9,6,0,3,0,7,8,2] [] [] t75754 = true := by
  decide +kernel
def t75753 : CertTree := (.conflictDup 1 3 9 11)
theorem t75753_ok : checkTreeNode 12 85 10 [4,1,9,0,6,0,3,0,7,8,2] [] [] t75753 = true := by
  decide +kernel
def t75752 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t75752_ok : checkTreeNode 12 85 10 [4,1,0,0,6,0,3,0,7,8,2] [9] [] t75752 = true := by
  decide +kernel
def t75751 : CertTree := (.branch false t114937 [(2,t114938),(5,t114939),(7,t114940)])
theorem t75751_ok : checkTreeNode 12 85 10 [4,1,0,8,6,0,3,0,7,9,2] [] [] t75751 = true := by
  dsimp only [t75751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114937_ok,t114938_ok,t114939_ok,t114940_ok]
  decide +kernel
def t75750 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2)] [])
theorem t75750_ok : checkTreeNode 12 85 10 [4,1,0,8,6,0,3,9,7,0,2] [] [] t75750 = true := by
  decide +kernel
def t75749 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75749_ok : checkTreeNode 12 85 10 [4,1,0,8,6,9,3,0,7,0,2] [] [] t75749 = true := by
  decide +kernel
def t75748 : CertTree := (.conflictDup 0 3 3 5)
theorem t75748_ok : checkTreeNode 12 85 10 [4,1,9,8,6,0,3,0,7,0,2] [] [] t75748 = true := by
  decide +kernel
def t75747 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t75747_ok : checkTreeNode 12 85 10 [4,1,0,8,6,0,3,0,7,0,2] [9] [] t75747 = true := by
  decide +kernel
def t75746 : CertTree := (.advance 9 11 t114936)
theorem t75746_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,3,0,9,8,2] [] [] t75746 = true := by
  dsimp only [t75746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114936_ok]
  decide +kernel
def t75745 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t75745_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,3,9,0,8,2] [] [] t75745 = true := by
  decide +kernel
def t75744 : CertTree := (.dual 15 [(1,p 0x5d72d0716830941442083c718838c2)] [])
theorem t75744_ok : checkTreeNode 12 85 10 [4,1,0,7,6,9,3,0,0,8,2] [] [] t75744 = true := by
  decide +kernel
def t75743 : CertTree := (.conflictDup 1 3 9 11)
theorem t75743_ok : checkTreeNode 12 85 10 [4,1,9,7,6,0,3,0,0,8,2] [] [] t75743 = true := by
  decide +kernel
def t75742 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t75742_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,3,0,0,8,2] [9] [] t75742 = true := by
  decide +kernel
def t75741 : CertTree := (.branch false t114932 [(2,t114933),(5,t114934),(7,t114935)])
theorem t75741_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,3,0,8,9,2] [] [] t75741 = true := by
  dsimp only [t75741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114932_ok,t114933_ok,t114934_ok,t114935_ok]
  decide +kernel
def t75740 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2)] [])
theorem t75740_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,3,9,8,0,2] [] [] t75740 = true := by
  decide +kernel
def t75739 : CertTree := (.dual 10002 [(667,p 0xb96a4972d07128308414420834618828c2),(333,p 0x2e5a9254941c420c2c518820c2)] [])
theorem t75739_ok : checkTreeNode 12 85 10 [4,1,0,7,6,9,3,0,8,0,2] [] [] t75739 = true := by
  decide +kernel
def t75738 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t75738_ok : checkTreeNode 12 85 10 [4,1,9,7,6,0,3,0,8,0,2] [] [] t75738 = true := by
  decide +kernel
def t75737 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t75737_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,3,0,8,0,2] [9] [] t75737 = true := by
  decide +kernel
def t75736 : CertTree := (.branch false t114927 [(3,t114928),(5,t114929),(7,t114930),(8,t114931)])
theorem t75736_ok : checkTreeNode 12 85 10 [4,1,7,0,6,0,3,0,0,9,2] [] [] t75736 = true := by
  dsimp only [t75736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114927_ok,t114928_ok,t114929_ok,t114930_ok,t114931_ok]
  decide +kernel
def t75735 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t75735_ok : checkTreeNode 12 85 10 [4,1,7,0,6,0,3,0,9,0,2] [] [] t75735 = true := by
  decide +kernel
def t75734 : CertTree := (.conflictDup 0 3 6 8)
theorem t75734_ok : checkTreeNode 12 85 10 [4,1,7,0,6,0,3,9,0,0,2] [] [] t75734 = true := by
  decide +kernel
def t75733 : CertTree := (.conflictDup 0 3 5 7)
theorem t75733_ok : checkTreeNode 12 85 10 [4,1,7,0,6,9,3,0,0,0,2] [] [] t75733 = true := by
  decide +kernel
def t75732 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t75732_ok : checkTreeNode 12 85 10 [4,1,7,9,6,0,3,0,0,0,2] [] [] t75732 = true := by
  decide +kernel
def t75731 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t75731_ok : checkTreeNode 12 85 10 [4,1,7,0,6,0,3,0,0,0,2] [9] [] t75731 = true := by
  decide +kernel
def t40842 : CertTree := (.advance 5 7 t75763)
theorem t40842_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,3,0,7,8,2] [] [] t40842 = true := by
  dsimp only [t40842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75763_ok]
  decide +kernel
def t40841 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40841_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,3,8,7,0,2] [] [] t40841 = true := by
  decide +kernel
def t40840 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d061682933c718838c2),(1250,p 0x5cb524890838b1c318818c2)] [])
theorem t40840_ok : checkTreeNode 12 85 9 [4,1,0,0,8,6,3,0,7,0,2] [] [] t40840 = true := by
  decide +kernel
def t40839 : CertTree := (.advance 5 7 t75762)
theorem t40839_ok : checkTreeNode 12 85 9 [4,1,0,8,0,6,3,0,7,0,2] [] [] t40839 = true := by
  dsimp only [t40839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75762_ok]
  decide +kernel
def t40838 : CertTree := (.conflictDup 1 3 5 7)
theorem t40838_ok : checkTreeNode 12 85 9 [4,1,8,0,0,6,3,0,7,0,2] [] [] t40838 = true := by
  decide +kernel
def t40837 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t40837_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,3,0,7,0,2] [8] [] t40837 = true := by
  decide +kernel
def t40836 : CertTree := (.advance 5 7 t75761)
theorem t40836_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,3,0,0,8,2] [] [] t40836 = true := by
  dsimp only [t40836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75761_ok]
  decide +kernel
def t40835 : CertTree := (.dual 10000 [(227,p 0x172d492e5a0e2d062641483c718830c2),(455,p 0x172d492a4a0e25061e394824418820c2),(682,p 0x172d49264a0e21061e314824418820c2),(2727,p 0x5294)] [])
theorem t40835_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,3,0,8,0,2] [] [] t40835 = true := by
  decide +kernel
def t40834 : CertTree := (.dual 10000 [(122,p 0x175cb4a05a4e2d262241483c718830c2),(488,p 0x175cb4a05a4e25262239482c518820c2),(731,p 0xbae4a5025271e314824418820c2),(976,p 0x5a94)] [])
theorem t40834_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,3,8,0,0,2] [] [] t40834 = true := by
  decide +kernel
def t40833 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t40833_ok : checkTreeNode 12 85 9 [4,1,0,7,8,6,3,0,0,0,2] [] [] t40833 = true := by
  decide +kernel
def t40832 : CertTree := (.conflictDup 1 3 5 7)
theorem t40832_ok : checkTreeNode 12 85 9 [4,1,8,7,0,6,3,0,0,0,2] [] [] t40832 = true := by
  decide +kernel
def t40831 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t40831_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,3,0,0,0,2] [8] [] t40831 = true := by
  decide +kernel
def t40830 : CertTree := (.advance 9 11 t75760)
theorem t40830_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,3,0,8,7,2] [] [] t40830 = true := by
  dsimp only [t40830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75760_ok]
  decide +kernel
def t40829 : CertTree := (.advance 9 11 t75759)
theorem t40829_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,3,8,0,7,2] [] [] t40829 = true := by
  dsimp only [t40829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75759_ok]
  decide +kernel
def t40828 : CertTree := (.advance 9 11 t75758)
theorem t40828_ok : checkTreeNode 12 85 9 [4,1,0,0,6,8,3,0,0,7,2] [] [] t40828 = true := by
  dsimp only [t40828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75758_ok]
  decide +kernel
def t40827 : CertTree := (.advance 9 11 t75757)
theorem t40827_ok : checkTreeNode 12 85 9 [4,1,0,8,6,0,3,0,0,7,2] [] [] t40827 = true := by
  dsimp only [t40827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75757_ok]
  decide +kernel
def t40826 : CertTree := (.conflictDup 1 3 9 11)
theorem t40826_ok : checkTreeNode 12 85 9 [4,1,8,0,6,0,3,0,0,7,2] [] [] t40826 = true := by
  decide +kernel
def t40825 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t40825_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,3,0,0,7,2] [8] [] t40825 = true := by
  decide +kernel
def t40824 : CertTree := (.branch false t75752 [(2,t75753),(3,t75754),(5,t75755),(7,t75756)])
theorem t40824_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,3,0,7,8,2] [] [] t40824 = true := by
  dsimp only [t40824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75752_ok,t75753_ok,t75754_ok,t75755_ok,t75756_ok]
  decide +kernel
def t40823 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40823_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,3,8,7,0,2] [] [] t40823 = true := by
  decide +kernel
def t40822 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d061682933c718838c2),(1250,p 0x5cb524890838b1c318818c2)] [])
theorem t40822_ok : checkTreeNode 12 85 9 [4,1,0,0,6,8,3,0,7,0,2] [] [] t40822 = true := by
  decide +kernel
def t40821 : CertTree := (.branch false t75747 [(2,t75748),(5,t75749),(7,t75750),(9,t75751)])
theorem t40821_ok : checkTreeNode 12 85 9 [4,1,0,8,6,0,3,0,7,0,2] [] [] t40821 = true := by
  dsimp only [t40821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75747_ok,t75748_ok,t75749_ok,t75750_ok,t75751_ok]
  decide +kernel
def t40820 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t40820_ok : checkTreeNode 12 85 9 [4,1,8,0,6,0,3,0,7,0,2] [] [] t40820 = true := by
  decide +kernel
def t40819 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t40819_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,3,0,7,0,2] [8] [] t40819 = true := by
  decide +kernel
def t40818 : CertTree := (.branch false t75742 [(2,t75743),(5,t75744),(7,t75745),(8,t75746)])
theorem t40818_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,3,0,0,8,2] [] [] t40818 = true := by
  dsimp only [t40818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75742_ok,t75743_ok,t75744_ok,t75745_ok,t75746_ok]
  decide +kernel
def t40817 : CertTree := (.branch false t75737 [(2,t75738),(5,t75739),(7,t75740),(9,t75741)])
theorem t40817_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,3,0,8,0,2] [] [] t40817 = true := by
  dsimp only [t40817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75737_ok,t75738_ok,t75739_ok,t75740_ok,t75741_ok]
  decide +kernel
def t40816 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40816_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,3,8,0,0,2] [] [] t40816 = true := by
  decide +kernel
def t40815 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t40815_ok : checkTreeNode 12 85 9 [4,1,0,7,6,8,3,0,0,0,2] [] [] t40815 = true := by
  decide +kernel
def t40814 : CertTree := (.conflictDup 0 3 3 5)
theorem t40814_ok : checkTreeNode 12 85 9 [4,1,8,7,6,0,3,0,0,0,2] [] [] t40814 = true := by
  decide +kernel
def t40813 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t40813_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,3,0,0,0,2] [8] [] t40813 = true := by
  decide +kernel
def t40812 : CertTree := (.branch false t75731 [(3,t75732),(5,t75733),(7,t75734),(8,t75735),(9,t75736)])
theorem t40812_ok : checkTreeNode 12 85 9 [4,1,7,0,6,0,3,0,0,0,2] [] [] t40812 = true := by
  dsimp only [t40812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75731_ok,t75732_ok,t75733_ok,t75734_ok,t75735_ok,t75736_ok]
  decide +kernel
def t20061 : CertTree := (.conflictDup 5 7 9 11)
theorem t20061_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,3,0,0,7,2] [] [] t20061 = true := by
  decide +kernel
def t20060 : CertTree := (.branch false t40837 [(2,t40838),(3,t40839),(4,t40840),(7,t40841),(9,t40842)])
theorem t20060_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,3,0,7,0,2] [] [] t20060 = true := by
  dsimp only [t20060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40837_ok,t40838_ok,t40839_ok,t40840_ok,t40841_ok,t40842_ok]
  decide +kernel
def t20059 : CertTree := (.dual 10000 [(1111,p 0x2eb96940949c4a4c44f24418820c2),(1111,p 0x2e4a523491c318818c2),(556,p 0xb5282108)] [])
theorem t20059_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,3,7,0,0,2] [] [] t20059 = true := by
  decide +kernel
def t20058 : CertTree := (.dual 10003 [(388,p 0x2ebae5a0e2d061682933c718838c2),(33,p 0x2ebae5a0e25061282913c718838c2),(129,p 0x175d1210710830b1c318818c2),(971,p 0xbae890838b1c318818c2),(129,p 0xba6890838b1c318818c2)] [])
theorem t20058_ok : checkTreeNode 12 85 8 [4,1,0,0,7,6,3,0,0,0,2] [] [] t20058 = true := by
  decide +kernel
def t20057 : CertTree := (.branch false t40831 [(2,t40832),(4,t40833),(7,t40834),(8,t40835),(9,t40836)])
theorem t20057_ok : checkTreeNode 12 85 8 [4,1,0,7,0,6,3,0,0,0,2] [] [] t20057 = true := by
  dsimp only [t20057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40831_ok,t40832_ok,t40833_ok,t40834_ok,t40835_ok,t40836_ok]
  decide +kernel
def t20056 : CertTree := (.dual 9998 [(312,p 0x2ebae5a0e2d062678e41872083102),(626,p 0x175d121071e58841842082102),(2187,p 0x174d12107162108)] [])
theorem t20056_ok : checkTreeNode 12 85 8 [4,1,7,0,0,6,3,0,0,0,2] [] [] t20056 = true := by
  decide +kernel
def t20055 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t20055_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,3,0,0,0,2] [7] [] t20055 = true := by
  decide +kernel
def t20054 : CertTree := (.branch false t40825 [(2,t40826),(3,t40827),(5,t40828),(7,t40829),(8,t40830)])
theorem t20054_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,3,0,0,7,2] [] [] t20054 = true := by
  dsimp only [t20054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40825_ok,t40826_ok,t40827_ok,t40828_ok,t40829_ok,t40830_ok]
  decide +kernel
def t20053 : CertTree := (.branch false t40819 [(2,t40820),(3,t40821),(5,t40822),(7,t40823),(9,t40824)])
theorem t20053_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,3,0,7,0,2] [] [] t20053 = true := by
  dsimp only [t20053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40819_ok,t40820_ok,t40821_ok,t40822_ok,t40823_ok,t40824_ok]
  decide +kernel
def t20052 : CertTree := (.dual 9999 [(952,p 0x2eb96940b49c990628f2c518828c2),(159,p 0x5c94a488e62891c318818c2),(318,p 0x1725290e63091c318818c2)] [])
theorem t20052_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,3,7,0,0,2] [] [] t20052 = true := by
  decide +kernel
def t20051 : CertTree := (.dual 10003 [(388,p 0x2ebae5a0e2d061682933c718838c2),(33,p 0x2ebae5a0e25061282913c718838c2),(129,p 0x175d1210710830b1c318818c2),(971,p 0xbae890838b1c318818c2),(129,p 0xba6890838b1c318818c2)] [])
theorem t20051_ok : checkTreeNode 12 85 8 [4,1,0,0,6,7,3,0,0,0,2] [] [] t20051 = true := by
  decide +kernel
def t20050 : CertTree := (.branch false t40813 [(2,t40814),(5,t40815),(7,t40816),(8,t40817),(9,t40818)])
theorem t20050_ok : checkTreeNode 12 85 8 [4,1,0,7,6,0,3,0,0,0,2] [] [] t20050 = true := by
  dsimp only [t20050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40813_ok,t40814_ok,t40815_ok,t40816_ok,t40817_ok,t40818_ok]
  decide +kernel
def t20049 : CertTree := (.advance 1 3 t40812)
theorem t20049_ok : checkTreeNode 12 85 8 [4,1,7,0,6,0,3,0,0,0,2] [] [] t20049 = true := by
  dsimp only [t20049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40812_ok]
  decide +kernel
def t20048 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t20048_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,3,0,0,0,2] [7] [] t20048 = true := by
  decide +kernel
def t9143 : CertTree := (.dual 11 [(1,p 0x5d72d2816939344f2c518828c2),(1,p 0x5c94a479648e18c4)] [])
theorem t9143_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,3,6,0,0,2] [] [] t9143 = true := by
  decide +kernel
def t9142 : CertTree := (.branch false t20055 [(2,t20056),(3,t20057),(4,t20058),(7,t20059),(8,t20060),(9,t20061)])
theorem t9142_ok : checkTreeNode 12 85 7 [4,1,0,0,0,6,3,0,0,0,2] [] [] t9142 = true := by
  dsimp only [t9142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20055_ok,t20056_ok,t20057_ok,t20058_ok,t20059_ok,t20060_ok,t20061_ok]
  decide +kernel
def t9141 : CertTree := (.branch false t20048 [(2,t20049),(3,t20050),(5,t20051),(7,t20052),(8,t20053),(9,t20054)])
theorem t9141_ok : checkTreeNode 12 85 7 [4,1,0,0,6,0,3,0,0,0,2] [] [] t9141 = true := by
  dsimp only [t9141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20048_ok,t20049_ok,t20050_ok,t20051_ok,t20052_ok,t20053_ok,t20054_ok]
  decide +kernel
end Pure12L85
