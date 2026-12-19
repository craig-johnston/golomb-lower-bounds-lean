import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210806 : CertTree := (.conflictDup 4 7 8 11)
theorem t210806_ok : checkTreeNode 12 85 17 [1,10,9,15,7,6,8,4,16,3,2] [] [] t210806 = true := by
  decide +kernel
def t210805 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210805_ok : checkTreeNode 12 85 17 [1,10,9,15,7,6,8,4,0,3,2] [16] [] t210805 = true := by
  decide +kernel
def t209924 : CertTree := (.conflictDup 1 3 8 11)
theorem t209924_ok : checkTreeNode 12 85 16 [1,8,12,14,10,6,7,4,15,3,2] [] [] t209924 = true := by
  decide +kernel
def t209923 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209923_ok : checkTreeNode 12 85 16 [1,8,12,14,10,6,7,4,0,3,2] [15] [] t209923 = true := by
  decide +kernel
def t209922 : CertTree := (.conflictDup 0 3 8 11)
theorem t209922_ok : checkTreeNode 12 85 16 [1,10,9,0,7,6,8,4,15,3,2] [] [] t209922 = true := by
  decide +kernel
def t209921 : CertTree := (.branch false t210805 [(8,t210806)])
theorem t209921_ok : checkTreeNode 12 85 16 [1,10,9,15,7,6,8,4,0,3,2] [] [] t209921 = true := by
  dsimp only [t209921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210805_ok,t210806_ok]
  decide +kernel
def t209920 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209920_ok : checkTreeNode 12 85 16 [1,10,9,0,7,6,8,4,0,3,2] [15] [] t209920 = true := by
  decide +kernel
def t207032 : CertTree := (.conflictDup 0 3 8 10)
theorem t207032_ok : checkTreeNode 12 85 15 [1,7,9,11,13,12,6,4,14,3,2] [] [] t207032 = true := by
  decide +kernel
def t207031 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t207031_ok : checkTreeNode 12 85 15 [1,7,9,11,13,12,6,4,0,3,2] [14] [] t207031 = true := by
  decide +kernel
def t207030 : CertTree := (.conflictDup 5 8 8 10)
theorem t207030_ok : checkTreeNode 12 85 15 [1,9,12,8,0,6,7,4,14,3,2] [] [] t207030 = true := by
  decide +kernel
def t207029 : CertTree := (.conflictDup 2 4 4 6)
theorem t207029_ok : checkTreeNode 12 85 15 [1,9,12,8,14,6,7,4,0,3,2] [] [] t207029 = true := by
  decide +kernel
def t207028 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t207028_ok : checkTreeNode 12 85 15 [1,9,12,8,0,6,7,4,0,3,2] [14] [] t207028 = true := by
  decide +kernel
def t207027 : CertTree := (.conflictDup 5 8 8 10)
theorem t207027_ok : checkTreeNode 12 85 15 [1,8,0,12,10,6,7,4,14,3,2] [] [] t207027 = true := by
  decide +kernel
def t207026 : CertTree := (.conflictDup 0 3 4 7)
theorem t207026_ok : checkTreeNode 12 85 15 [1,8,14,12,10,6,7,4,0,3,2] [] [] t207026 = true := by
  decide +kernel
def t207025 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207025_ok : checkTreeNode 12 85 15 [1,8,0,12,10,6,7,4,0,3,2] [14] [] t207025 = true := by
  decide +kernel
def t207024 : CertTree := (.conflictDup 5 8 8 10)
theorem t207024_ok : checkTreeNode 12 85 15 [1,8,12,0,10,6,7,4,14,3,2] [] [] t207024 = true := by
  decide +kernel
def t207023 : CertTree := (.branch false t209923 [(8,t209924)])
theorem t207023_ok : checkTreeNode 12 85 15 [1,8,12,14,10,6,7,4,0,3,2] [] [] t207023 = true := by
  dsimp only [t207023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209923_ok,t209924_ok]
  decide +kernel
def t207022 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207022_ok : checkTreeNode 12 85 15 [1,8,12,0,10,6,7,4,0,3,2] [14] [] t207022 = true := by
  decide +kernel
def t207021 : CertTree := (.conflictDup 5 8 8 10)
theorem t207021_ok : checkTreeNode 12 85 15 [1,8,0,10,12,6,7,4,14,3,2] [] [] t207021 = true := by
  decide +kernel
def t207020 : CertTree := (.conflictDup 1 3 3 5)
theorem t207020_ok : checkTreeNode 12 85 15 [1,8,14,10,12,6,7,4,0,3,2] [] [] t207020 = true := by
  decide +kernel
def t207019 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207019_ok : checkTreeNode 12 85 15 [1,8,0,10,12,6,7,4,0,3,2] [14] [] t207019 = true := by
  decide +kernel
def t207018 : CertTree := (.conflictDup 5 8 8 10)
theorem t207018_ok : checkTreeNode 12 85 15 [1,8,12,10,0,6,7,4,14,3,2] [] [] t207018 = true := by
  decide +kernel
def t207017 : CertTree := (.conflictDup 0 4 4 8)
theorem t207017_ok : checkTreeNode 12 85 15 [1,8,12,10,14,6,7,4,0,3,2] [] [] t207017 = true := by
  decide +kernel
def t207016 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t207016_ok : checkTreeNode 12 85 15 [1,8,12,10,0,6,7,4,0,3,2] [14] [] t207016 = true := by
  decide +kernel
def t207015 : CertTree := (.conflictDup 0 3 8 11)
theorem t207015_ok : checkTreeNode 12 85 15 [1,8,10,12,0,6,7,4,14,3,2] [] [] t207015 = true := by
  decide +kernel
def t207014 : CertTree := (.conflictDup 0 4 4 8)
theorem t207014_ok : checkTreeNode 12 85 15 [1,8,10,12,14,6,7,4,0,3,2] [] [] t207014 = true := by
  decide +kernel
def t207013 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t207013_ok : checkTreeNode 12 85 15 [1,8,10,12,0,6,7,4,0,3,2] [14] [] t207013 = true := by
  decide +kernel
def t207012 : CertTree := (.branch false t209920 [(3,t209921),(8,t209922)])
theorem t207012_ok : checkTreeNode 12 85 15 [1,10,9,0,7,6,8,4,0,3,2] [] [] t207012 = true := by
  dsimp only [t207012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209920_ok,t209921_ok,t209922_ok]
  decide +kernel
def t198514 : CertTree := (.conflictDup 4 6 7 10)
theorem t198514_ok : checkTreeNode 12 85 14 [1,7,0,12,11,9,6,4,13,3,2] [] [] t198514 = true := by
  decide +kernel
def t198513 : CertTree := (.conflictDup 1 3 4 6)
theorem t198513_ok : checkTreeNode 12 85 14 [1,7,13,12,11,9,6,4,0,3,2] [] [] t198513 = true := by
  decide +kernel
def t198512 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198512_ok : checkTreeNode 12 85 14 [1,7,0,12,11,9,6,4,0,3,2] [13] [] t198512 = true := by
  decide +kernel
def t198511 : CertTree := (.conflictDup 3 5 6 9)
theorem t198511_ok : checkTreeNode 12 85 14 [1,7,0,11,12,9,6,4,13,3,2] [] [] t198511 = true := by
  decide +kernel
def t198510 : CertTree := (.conflictDup 1 4 4 8)
theorem t198510_ok : checkTreeNode 12 85 14 [1,7,13,11,12,9,6,4,0,3,2] [] [] t198510 = true := by
  decide +kernel
def t198509 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198509_ok : checkTreeNode 12 85 14 [1,7,0,11,12,9,6,4,0,3,2] [13] [] t198509 = true := by
  decide +kernel
def t198508 : CertTree := (.conflictDup 5 7 8 11)
theorem t198508_ok : checkTreeNode 12 85 14 [1,7,0,11,9,12,6,4,13,3,2] [] [] t198508 = true := by
  decide +kernel
def t198507 : CertTree := (.conflictDup 1 4 4 8)
theorem t198507_ok : checkTreeNode 12 85 14 [1,7,13,11,9,12,6,4,0,3,2] [] [] t198507 = true := by
  decide +kernel
def t198506 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198506_ok : checkTreeNode 12 85 14 [1,7,0,11,9,12,6,4,0,3,2] [13] [] t198506 = true := by
  decide +kernel
def t198505 : CertTree := (.conflictDup 1 3 8 11)
theorem t198505_ok : checkTreeNode 12 85 14 [1,7,11,12,9,0,6,4,13,3,2] [] [] t198505 = true := by
  decide +kernel
def t198504 : CertTree := (.conflictDup 2 4 5 8)
theorem t198504_ok : checkTreeNode 12 85 14 [1,7,11,12,9,13,6,4,0,3,2] [] [] t198504 = true := by
  decide +kernel
def t198503 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198503_ok : checkTreeNode 12 85 14 [1,7,11,12,9,0,6,4,0,3,2] [13] [] t198503 = true := by
  decide +kernel
def t198502 : CertTree := (.conflictDup 5 7 8 11)
theorem t198502_ok : checkTreeNode 12 85 14 [1,7,0,9,11,12,6,4,13,3,2] [] [] t198502 = true := by
  decide +kernel
def t198501 : CertTree := (.conflictDup 2 4 5 8)
theorem t198501_ok : checkTreeNode 12 85 14 [1,7,13,9,11,12,6,4,0,3,2] [] [] t198501 = true := by
  decide +kernel
def t198500 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198500_ok : checkTreeNode 12 85 14 [1,7,0,9,11,12,6,4,0,3,2] [13] [] t198500 = true := by
  decide +kernel
def t198499 : CertTree := (.conflictDup 1 3 8 11)
theorem t198499_ok : checkTreeNode 12 85 14 [1,7,11,9,12,0,6,4,13,3,2] [] [] t198499 = true := by
  decide +kernel
def t198498 : CertTree := (.conflictDup 0 3 5 7)
theorem t198498_ok : checkTreeNode 12 85 14 [1,7,11,9,12,13,6,4,0,3,2] [] [] t198498 = true := by
  decide +kernel
def t198497 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198497_ok : checkTreeNode 12 85 14 [1,7,11,9,12,0,6,4,0,3,2] [13] [] t198497 = true := by
  decide +kernel
def t198496 : CertTree := (.conflictDup 5 7 8 11)
theorem t198496_ok : checkTreeNode 12 85 14 [1,7,9,0,11,12,6,4,13,3,2] [] [] t198496 = true := by
  decide +kernel
def t198495 : CertTree := (.conflictDup 2 4 5 8)
theorem t198495_ok : checkTreeNode 12 85 14 [1,7,9,13,11,12,6,4,0,3,2] [] [] t198495 = true := by
  decide +kernel
def t198494 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198494_ok : checkTreeNode 12 85 14 [1,7,9,0,11,12,6,4,0,3,2] [13] [] t198494 = true := by
  decide +kernel
def t198493 : CertTree := (.conflictDup 1 3 8 10)
theorem t198493_ok : checkTreeNode 12 85 14 [1,7,9,12,11,0,6,4,13,3,2] [] [] t198493 = true := by
  decide +kernel
def t198492 : CertTree := (.conflictDup 3 5 5 8)
theorem t198492_ok : checkTreeNode 12 85 14 [1,7,9,12,11,13,6,4,0,3,2] [] [] t198492 = true := by
  decide +kernel
def t198491 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198491_ok : checkTreeNode 12 85 14 [1,7,9,12,11,0,6,4,0,3,2] [13] [] t198491 = true := by
  decide +kernel
def t198490 : CertTree := (.conflictDup 5 7 8 11)
theorem t198490_ok : checkTreeNode 12 85 14 [1,7,9,11,0,12,6,4,13,3,2] [] [] t198490 = true := by
  decide +kernel
def t198489 : CertTree := (.branch false t207031 [(8,t207032)])
theorem t198489_ok : checkTreeNode 12 85 14 [1,7,9,11,13,12,6,4,0,3,2] [] [] t198489 = true := by
  dsimp only [t198489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207031_ok,t207032_ok]
  decide +kernel
def t198488 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t198488_ok : checkTreeNode 12 85 14 [1,7,9,11,0,12,6,4,0,3,2] [13] [] t198488 = true := by
  decide +kernel
def t198487 : CertTree := (.conflictDup 1 3 8 10)
theorem t198487_ok : checkTreeNode 12 85 14 [1,7,9,11,12,0,6,4,13,3,2] [] [] t198487 = true := by
  decide +kernel
def t198486 : CertTree := (.conflictDup 3 5 5 8)
theorem t198486_ok : checkTreeNode 12 85 14 [1,7,9,11,12,13,6,4,0,3,2] [] [] t198486 = true := by
  decide +kernel
def t198485 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198485_ok : checkTreeNode 12 85 14 [1,7,9,11,12,0,6,4,0,3,2] [13] [] t198485 = true := by
  decide +kernel
def t198484 : CertTree := (.branch false t207028 [(4,t207029),(8,t207030)])
theorem t198484_ok : checkTreeNode 12 85 14 [1,9,12,8,0,6,7,4,0,3,2] [] [] t198484 = true := by
  dsimp only [t198484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207028_ok,t207029_ok,t207030_ok]
  decide +kernel
def t198483 : CertTree := (.branch false t207025 [(2,t207026),(8,t207027)])
theorem t198483_ok : checkTreeNode 12 85 14 [1,8,0,12,10,6,7,4,0,3,2] [] [] t198483 = true := by
  dsimp only [t198483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207025_ok,t207026_ok,t207027_ok]
  decide +kernel
def t198482 : CertTree := (.branch false t207022 [(3,t207023),(8,t207024)])
theorem t198482_ok : checkTreeNode 12 85 14 [1,8,12,0,10,6,7,4,0,3,2] [] [] t198482 = true := by
  dsimp only [t198482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207022_ok,t207023_ok,t207024_ok]
  decide +kernel
def t198481 : CertTree := (.branch false t207019 [(2,t207020),(8,t207021)])
theorem t198481_ok : checkTreeNode 12 85 14 [1,8,0,10,12,6,7,4,0,3,2] [] [] t198481 = true := by
  dsimp only [t198481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207019_ok,t207020_ok,t207021_ok]
  decide +kernel
def t198480 : CertTree := (.branch false t207016 [(4,t207017),(8,t207018)])
theorem t198480_ok : checkTreeNode 12 85 14 [1,8,12,10,0,6,7,4,0,3,2] [] [] t198480 = true := by
  dsimp only [t198480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207016_ok,t207017_ok,t207018_ok]
  decide +kernel
def t198479 : CertTree := (.branch false t207013 [(4,t207014),(8,t207015)])
theorem t198479_ok : checkTreeNode 12 85 14 [1,8,10,12,0,6,7,4,0,3,2] [] [] t198479 = true := by
  dsimp only [t198479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207013_ok,t207014_ok,t207015_ok]
  decide +kernel
def t198478 : CertTree := (.advance 5 7 t207012)
theorem t198478_ok : checkTreeNode 12 85 14 [1,10,9,0,7,6,8,4,0,3,2] [] [] t198478 = true := by
  dsimp only [t198478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207012_ok]
  decide +kernel
def t179538 : CertTree := (.conflictDup 5 7 8 10)
theorem t179538_ok : checkTreeNode 12 85 13 [1,7,0,0,11,9,6,4,12,3,2] [] [] t179538 = true := by
  decide +kernel
def t179537 : CertTree := (.branch false t198512 [(2,t198513),(8,t198514)])
theorem t179537_ok : checkTreeNode 12 85 13 [1,7,0,12,11,9,6,4,0,3,2] [] [] t179537 = true := by
  dsimp only [t179537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198512_ok,t198513_ok,t198514_ok]
  decide +kernel
def t179536 : CertTree := (.conflictDup 1 3 5 8)
theorem t179536_ok : checkTreeNode 12 85 13 [1,7,12,0,11,9,6,4,0,3,2] [] [] t179536 = true := by
  decide +kernel
def t179535 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t179535_ok : checkTreeNode 12 85 13 [1,7,0,0,11,9,6,4,0,3,2] [12] [] t179535 = true := by
  decide +kernel
def t179534 : CertTree := (.conflictDup 5 7 8 10)
theorem t179534_ok : checkTreeNode 12 85 13 [1,7,0,11,0,9,6,4,12,3,2] [] [] t179534 = true := by
  decide +kernel
def t179533 : CertTree := (.branch false t198509 [(2,t198510),(8,t198511)])
theorem t179533_ok : checkTreeNode 12 85 13 [1,7,0,11,12,9,6,4,0,3,2] [] [] t179533 = true := by
  dsimp only [t179533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198509_ok,t198510_ok,t198511_ok]
  decide +kernel
def t179532 : CertTree := (.conflictDup 1 3 5 8)
theorem t179532_ok : checkTreeNode 12 85 13 [1,7,12,11,0,9,6,4,0,3,2] [] [] t179532 = true := by
  decide +kernel
def t179531 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t179531_ok : checkTreeNode 12 85 13 [1,7,0,11,0,9,6,4,0,3,2] [12] [] t179531 = true := by
  decide +kernel
def t179530 : CertTree := (.conflictDup 5 7 8 11)
theorem t179530_ok : checkTreeNode 12 85 13 [1,7,0,0,9,11,6,4,12,3,2] [] [] t179530 = true := by
  decide +kernel
def t179529 : CertTree := (.conflictDup 3 5 5 8)
theorem t179529_ok : checkTreeNode 12 85 13 [1,7,0,12,9,11,6,4,0,3,2] [] [] t179529 = true := by
  decide +kernel
def t179528 : CertTree := (.conflictDup 0 3 4 6)
theorem t179528_ok : checkTreeNode 12 85 13 [1,7,12,0,9,11,6,4,0,3,2] [] [] t179528 = true := by
  decide +kernel
def t179527 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t179527_ok : checkTreeNode 12 85 13 [1,7,0,0,9,11,6,4,0,3,2] [12] [] t179527 = true := by
  decide +kernel
def t179526 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t179526_ok : checkTreeNode 12 85 13 [1,7,0,11,9,0,6,4,12,3,2] [] [] t179526 = true := by
  decide +kernel
def t179525 : CertTree := (.branch false t198506 [(2,t198507),(8,t198508)])
theorem t179525_ok : checkTreeNode 12 85 13 [1,7,0,11,9,12,6,4,0,3,2] [] [] t179525 = true := by
  dsimp only [t179525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198506_ok,t198507_ok,t198508_ok]
  decide +kernel
def t179524 : CertTree := (.conflictDup 0 3 3 5)
theorem t179524_ok : checkTreeNode 12 85 13 [1,7,12,11,9,0,6,4,0,3,2] [] [] t179524 = true := by
  decide +kernel
def t179523 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t179523_ok : checkTreeNode 12 85 13 [1,7,0,11,9,0,6,4,0,3,2] [12] [] t179523 = true := by
  decide +kernel
def t179522 : CertTree := (.conflictDup 0 3 7 10)
theorem t179522_ok : checkTreeNode 12 85 13 [1,7,11,0,9,0,6,4,12,3,2] [] [] t179522 = true := by
  decide +kernel
def t179521 : CertTree := (.conflictDup 1 3 5 7)
theorem t179521_ok : checkTreeNode 12 85 13 [1,7,11,0,9,12,6,4,0,3,2] [] [] t179521 = true := by
  decide +kernel
def t179520 : CertTree := (.branch false t198503 [(5,t198504),(8,t198505)])
theorem t179520_ok : checkTreeNode 12 85 13 [1,7,11,12,9,0,6,4,0,3,2] [] [] t179520 = true := by
  dsimp only [t179520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198503_ok,t198504_ok,t198505_ok]
  decide +kernel
def t179519 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t179519_ok : checkTreeNode 12 85 13 [1,7,11,0,9,0,6,4,0,3,2] [12] [] t179519 = true := by
  decide +kernel
def t179518 : CertTree := (.conflictDup 5 7 8 11)
theorem t179518_ok : checkTreeNode 12 85 13 [1,7,0,9,0,11,6,4,12,3,2] [] [] t179518 = true := by
  decide +kernel
def t179517 : CertTree := (.conflictDup 3 5 5 8)
theorem t179517_ok : checkTreeNode 12 85 13 [1,7,0,9,12,11,6,4,0,3,2] [] [] t179517 = true := by
  decide +kernel
def t179516 : CertTree := (.conflictDup 2 4 5 8)
theorem t179516_ok : checkTreeNode 12 85 13 [1,7,12,9,0,11,6,4,0,3,2] [] [] t179516 = true := by
  decide +kernel
def t179515 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t179515_ok : checkTreeNode 12 85 13 [1,7,0,9,0,11,6,4,0,3,2] [12] [] t179515 = true := by
  decide +kernel
def t179514 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t179514_ok : checkTreeNode 12 85 13 [1,7,0,9,11,0,6,4,12,3,2] [] [] t179514 = true := by
  decide +kernel
def t179513 : CertTree := (.branch false t198500 [(2,t198501),(8,t198502)])
theorem t179513_ok : checkTreeNode 12 85 13 [1,7,0,9,11,12,6,4,0,3,2] [] [] t179513 = true := by
  dsimp only [t179513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198500_ok,t198501_ok,t198502_ok]
  decide +kernel
def t179512 : CertTree := (.conflictDup 0 3 3 5)
theorem t179512_ok : checkTreeNode 12 85 13 [1,7,12,9,11,0,6,4,0,3,2] [] [] t179512 = true := by
  decide +kernel
def t179511 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t179511_ok : checkTreeNode 12 85 13 [1,7,0,9,11,0,6,4,0,3,2] [12] [] t179511 = true := by
  decide +kernel
def t179510 : CertTree := (.conflictDup 0 3 7 10)
theorem t179510_ok : checkTreeNode 12 85 13 [1,7,11,9,0,0,6,4,12,3,2] [] [] t179510 = true := by
  decide +kernel
def t179509 : CertTree := (.conflictDup 1 3 5 7)
theorem t179509_ok : checkTreeNode 12 85 13 [1,7,11,9,0,12,6,4,0,3,2] [] [] t179509 = true := by
  decide +kernel
def t179508 : CertTree := (.branch false t198497 [(5,t198498),(8,t198499)])
theorem t179508_ok : checkTreeNode 12 85 13 [1,7,11,9,12,0,6,4,0,3,2] [] [] t179508 = true := by
  dsimp only [t179508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198497_ok,t198498_ok,t198499_ok]
  decide +kernel
def t179507 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t179507_ok : checkTreeNode 12 85 13 [1,7,11,9,0,0,6,4,0,3,2] [12] [] t179507 = true := by
  decide +kernel
def t179506 : CertTree := (.conflictDup 0 3 8 11)
theorem t179506_ok : checkTreeNode 12 85 13 [1,7,9,0,11,0,6,4,12,3,2] [] [] t179506 = true := by
  decide +kernel
def t179505 : CertTree := (.branch false t198494 [(3,t198495),(8,t198496)])
theorem t179505_ok : checkTreeNode 12 85 13 [1,7,9,0,11,12,6,4,0,3,2] [] [] t179505 = true := by
  dsimp only [t179505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198494_ok,t198495_ok,t198496_ok]
  decide +kernel
def t179504 : CertTree := (.branch false t198491 [(5,t198492),(8,t198493)])
theorem t179504_ok : checkTreeNode 12 85 13 [1,7,9,12,11,0,6,4,0,3,2] [] [] t179504 = true := by
  dsimp only [t179504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198491_ok,t198492_ok,t198493_ok]
  decide +kernel
def t179503 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t179503_ok : checkTreeNode 12 85 13 [1,7,9,0,11,0,6,4,0,3,2] [12] [] t179503 = true := by
  decide +kernel
def t179502 : CertTree := (.conflictDup 0 3 8 11)
theorem t179502_ok : checkTreeNode 12 85 13 [1,7,9,11,0,0,6,4,12,3,2] [] [] t179502 = true := by
  decide +kernel
def t179501 : CertTree := (.branch false t198488 [(4,t198489),(8,t198490)])
theorem t179501_ok : checkTreeNode 12 85 13 [1,7,9,11,0,12,6,4,0,3,2] [] [] t179501 = true := by
  dsimp only [t179501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198488_ok,t198489_ok,t198490_ok]
  decide +kernel
def t179500 : CertTree := (.branch false t198485 [(5,t198486),(8,t198487)])
theorem t179500_ok : checkTreeNode 12 85 13 [1,7,9,11,12,0,6,4,0,3,2] [] [] t179500 = true := by
  dsimp only [t179500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198485_ok,t198486_ok,t198487_ok]
  decide +kernel
def t179499 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t179499_ok : checkTreeNode 12 85 13 [1,7,9,11,0,0,6,4,0,3,2] [12] [] t179499 = true := by
  decide +kernel
def t179498 : CertTree := (.conflictDup 5 8 8 11)
theorem t179498_ok : checkTreeNode 12 85 13 [1,9,0,8,0,6,7,4,12,3,2] [] [] t179498 = true := by
  decide +kernel
def t179497 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c34418820c2),(3334,p 0x18c6)] [])
theorem t179497_ok : checkTreeNode 12 85 13 [1,9,0,8,12,6,7,4,0,3,2] [] [] t179497 = true := by
  decide +kernel
def t179496 : CertTree := (.advance 5 7 t198484)
theorem t179496_ok : checkTreeNode 12 85 13 [1,9,12,8,0,6,7,4,0,3,2] [] [] t179496 = true := by
  dsimp only [t179496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198484_ok]
  decide +kernel
def t179495 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t179495_ok : checkTreeNode 12 85 13 [1,9,0,8,0,6,7,4,0,3,2] [12] [] t179495 = true := by
  decide +kernel
def t179494 : CertTree := (.conflictDup 5 8 8 11)
theorem t179494_ok : checkTreeNode 12 85 13 [1,8,0,0,10,6,7,4,12,3,2] [] [] t179494 = true := by
  decide +kernel
def t179493 : CertTree := (.advance 5 7 t198483)
theorem t179493_ok : checkTreeNode 12 85 13 [1,8,0,12,10,6,7,4,0,3,2] [] [] t179493 = true := by
  dsimp only [t179493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198483_ok]
  decide +kernel
def t179492 : CertTree := (.advance 5 7 t198482)
theorem t179492_ok : checkTreeNode 12 85 13 [1,8,12,0,10,6,7,4,0,3,2] [] [] t179492 = true := by
  dsimp only [t179492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198482_ok]
  decide +kernel
def t179491 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t179491_ok : checkTreeNode 12 85 13 [1,8,0,0,10,6,7,4,0,3,2] [12] [] t179491 = true := by
  decide +kernel
def t179490 : CertTree := (.conflictDup 5 8 8 11)
theorem t179490_ok : checkTreeNode 12 85 13 [1,8,0,10,0,6,7,4,12,3,2] [] [] t179490 = true := by
  decide +kernel
def t179489 : CertTree := (.advance 5 7 t198481)
theorem t179489_ok : checkTreeNode 12 85 13 [1,8,0,10,12,6,7,4,0,3,2] [] [] t179489 = true := by
  dsimp only [t179489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198481_ok]
  decide +kernel
def t179488 : CertTree := (.advance 5 7 t198480)
theorem t179488_ok : checkTreeNode 12 85 13 [1,8,12,10,0,6,7,4,0,3,2] [] [] t179488 = true := by
  dsimp only [t179488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198480_ok]
  decide +kernel
def t179487 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t179487_ok : checkTreeNode 12 85 13 [1,8,0,10,0,6,7,4,0,3,2] [12] [] t179487 = true := by
  decide +kernel
def t179486 : CertTree := (.conflictDup 5 8 8 11)
theorem t179486_ok : checkTreeNode 12 85 13 [1,8,10,0,0,6,7,4,12,3,2] [] [] t179486 = true := by
  decide +kernel
def t179485 : CertTree := (.conflictDup 1 3 4 6)
theorem t179485_ok : checkTreeNode 12 85 13 [1,8,10,0,12,6,7,4,0,3,2] [] [] t179485 = true := by
  decide +kernel
def t179484 : CertTree := (.advance 5 7 t198479)
theorem t179484_ok : checkTreeNode 12 85 13 [1,8,10,12,0,6,7,4,0,3,2] [] [] t179484 = true := by
  dsimp only [t179484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198479_ok]
  decide +kernel
def t179483 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t179483_ok : checkTreeNode 12 85 13 [1,8,10,0,0,6,7,4,0,3,2] [12] [] t179483 = true := by
  decide +kernel
def t179482 : CertTree := (.advance 4 6 t198478)
theorem t179482_ok : checkTreeNode 12 85 13 [1,10,9,0,7,6,8,4,0,3,2] [] [] t179482 = true := by
  dsimp only [t179482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198478_ok]
  decide +kernel
def t179481 : CertTree := (.conflictDup 2 4 8 11)
theorem t179481_ok : checkTreeNode 12 85 13 [1,10,9,8,7,6,0,4,12,3,2] [] [] t179481 = true := by
  decide +kernel
def t179480 : CertTree := (.dual 20 [(1,p 0xb96940949c4a4c),(2,p 0x2e5a50)] [])
theorem t179480_ok : checkTreeNode 12 85 13 [1,10,9,8,7,6,12,4,0,3,2] [] [] t179480 = true := by
  decide +kernel
def t179479 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179479_ok : checkTreeNode 12 85 13 [1,10,9,8,7,6,0,4,0,3,2] [12] [] t179479 = true := by
  decide +kernel
def t179478 : CertTree := (.conflictDup 2 4 8 11)
theorem t179478_ok : checkTreeNode 12 85 13 [1,10,8,9,7,6,0,4,12,3,2] [] [] t179478 = true := by
  decide +kernel
def t179477 : CertTree := (.conflictDup 3 5 6 8)
theorem t179477_ok : checkTreeNode 12 85 13 [1,10,8,9,7,6,12,4,0,3,2] [] [] t179477 = true := by
  decide +kernel
def t179476 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179476_ok : checkTreeNode 12 85 13 [1,10,8,9,7,6,0,4,0,3,2] [12] [] t179476 = true := by
  decide +kernel
def t179475 : CertTree := (.conflictDup 5 7 7 9)
theorem t179475_ok : checkTreeNode 12 85 13 [1,8,0,11,7,6,10,4,12,3,2] [] [] t179475 = true := by
  decide +kernel
def t179474 : CertTree := (.conflictDup 1 3 5 8)
theorem t179474_ok : checkTreeNode 12 85 13 [1,8,12,11,7,6,10,4,0,3,2] [] [] t179474 = true := by
  decide +kernel
def t179473 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179473_ok : checkTreeNode 12 85 13 [1,8,0,11,7,6,10,4,0,3,2] [12] [] t179473 = true := by
  decide +kernel
def t179472 : CertTree := (.conflictDup 3 5 8 11)
theorem t179472_ok : checkTreeNode 12 85 13 [1,8,11,10,7,6,0,4,12,3,2] [] [] t179472 = true := by
  decide +kernel
def t179471 : CertTree := (.conflictDup 1 4 4 8)
theorem t179471_ok : checkTreeNode 12 85 13 [1,8,11,10,7,6,12,4,0,3,2] [] [] t179471 = true := by
  decide +kernel
def t179470 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179470_ok : checkTreeNode 12 85 13 [1,8,11,10,7,6,0,4,0,3,2] [12] [] t179470 = true := by
  decide +kernel
def t179469 : CertTree := (.conflictDup 5 7 8 11)
theorem t179469_ok : checkTreeNode 12 85 13 [1,8,10,0,7,6,11,4,12,3,2] [] [] t179469 = true := by
  decide +kernel
def t179468 : CertTree := (.conflictDup 0 3 3 5)
theorem t179468_ok : checkTreeNode 12 85 13 [1,8,10,12,7,6,11,4,0,3,2] [] [] t179468 = true := by
  decide +kernel
def t179467 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t179467_ok : checkTreeNode 12 85 13 [1,8,10,0,7,6,11,4,0,3,2] [12] [] t179467 = true := by
  decide +kernel
def t147108 : CertTree := (.conflictDup 5 7 7 9)
theorem t147108_ok : checkTreeNode 12 85 12 [1,7,0,0,0,9,6,4,11,3,2] [] [] t147108 = true := by
  decide +kernel
def t147107 : CertTree := (.branch false t179535 [(2,t179536),(3,t179537),(8,t179538)])
theorem t147107_ok : checkTreeNode 12 85 12 [1,7,0,0,11,9,6,4,0,3,2] [] [] t147107 = true := by
  dsimp only [t147107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179535_ok,t179536_ok,t179537_ok,t179538_ok]
  decide +kernel
def t147106 : CertTree := (.branch false t179531 [(2,t179532),(4,t179533),(8,t179534)])
theorem t147106_ok : checkTreeNode 12 85 12 [1,7,0,11,0,9,6,4,0,3,2] [] [] t147106 = true := by
  dsimp only [t147106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179531_ok,t179532_ok,t179533_ok,t179534_ok]
  decide +kernel
def t147105 : CertTree := (.conflictDup 0 3 5 8)
theorem t147105_ok : checkTreeNode 12 85 12 [1,7,11,0,0,9,6,4,0,3,2] [] [] t147105 = true := by
  decide +kernel
def t147104 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t147104_ok : checkTreeNode 12 85 12 [1,7,0,0,0,9,6,4,0,3,2] [11] [] t147104 = true := by
  decide +kernel
def t147103 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t147103_ok : checkTreeNode 12 85 12 [1,7,0,0,9,0,6,4,11,3,2] [] [] t147103 = true := by
  decide +kernel
def t147102 : CertTree := (.branch false t179527 [(2,t179528),(3,t179529),(8,t179530)])
theorem t147102_ok : checkTreeNode 12 85 12 [1,7,0,0,9,11,6,4,0,3,2] [] [] t147102 = true := by
  dsimp only [t147102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179527_ok,t179528_ok,t179529_ok,t179530_ok]
  decide +kernel
def t147101 : CertTree := (.branch false t179523 [(2,t179524),(5,t179525),(8,t179526)])
theorem t147101_ok : checkTreeNode 12 85 12 [1,7,0,11,9,0,6,4,0,3,2] [] [] t147101 = true := by
  dsimp only [t147101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179523_ok,t179524_ok,t179525_ok,t179526_ok]
  decide +kernel
def t147100 : CertTree := (.branch false t179519 [(3,t179520),(5,t179521),(8,t179522)])
theorem t147100_ok : checkTreeNode 12 85 12 [1,7,11,0,9,0,6,4,0,3,2] [] [] t147100 = true := by
  dsimp only [t147100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179519_ok,t179520_ok,t179521_ok,t179522_ok]
  decide +kernel
def t147099 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t147099_ok : checkTreeNode 12 85 12 [1,7,0,0,9,0,6,4,0,3,2] [11] [] t147099 = true := by
  decide +kernel
def t147098 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t147098_ok : checkTreeNode 12 85 12 [1,7,0,9,0,0,6,4,11,3,2] [] [] t147098 = true := by
  decide +kernel
def t147097 : CertTree := (.branch false t179515 [(2,t179516),(4,t179517),(8,t179518)])
theorem t147097_ok : checkTreeNode 12 85 12 [1,7,0,9,0,11,6,4,0,3,2] [] [] t147097 = true := by
  dsimp only [t147097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179515_ok,t179516_ok,t179517_ok,t179518_ok]
  decide +kernel
def t147096 : CertTree := (.branch false t179511 [(2,t179512),(5,t179513),(8,t179514)])
theorem t147096_ok : checkTreeNode 12 85 12 [1,7,0,9,11,0,6,4,0,3,2] [] [] t147096 = true := by
  dsimp only [t147096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179511_ok,t179512_ok,t179513_ok,t179514_ok]
  decide +kernel
def t147095 : CertTree := (.branch false t179507 [(4,t179508),(5,t179509),(8,t179510)])
theorem t147095_ok : checkTreeNode 12 85 12 [1,7,11,9,0,0,6,4,0,3,2] [] [] t147095 = true := by
  dsimp only [t147095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179507_ok,t179508_ok,t179509_ok,t179510_ok]
  decide +kernel
def t147094 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t147094_ok : checkTreeNode 12 85 12 [1,7,0,9,0,0,6,4,0,3,2] [11] [] t147094 = true := by
  decide +kernel
def t147093 : CertTree := (.conflictDup 1 3 8 11)
theorem t147093_ok : checkTreeNode 12 85 12 [1,7,9,0,0,0,6,4,11,3,2] [] [] t147093 = true := by
  decide +kernel
def t147092 : CertTree := (.conflictDup 0 3 5 7)
theorem t147092_ok : checkTreeNode 12 85 12 [1,7,9,0,0,11,6,4,0,3,2] [] [] t147092 = true := by
  decide +kernel
def t147091 : CertTree := (.branch false t179503 [(3,t179504),(5,t179505),(8,t179506)])
theorem t147091_ok : checkTreeNode 12 85 12 [1,7,9,0,11,0,6,4,0,3,2] [] [] t147091 = true := by
  dsimp only [t147091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179503_ok,t179504_ok,t179505_ok,t179506_ok]
  decide +kernel
def t147090 : CertTree := (.branch false t179499 [(4,t179500),(5,t179501),(8,t179502)])
theorem t147090_ok : checkTreeNode 12 85 12 [1,7,9,11,0,0,6,4,0,3,2] [] [] t147090 = true := by
  dsimp only [t147090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179499_ok,t179500_ok,t179501_ok,t179502_ok]
  decide +kernel
def t147089 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t147089_ok : checkTreeNode 12 85 12 [1,7,9,0,0,0,6,4,0,3,2] [11] [] t147089 = true := by
  decide +kernel
def t147088 : CertTree := (.branch false t179495 [(2,t179496),(4,t179497),(8,t179498)])
theorem t147088_ok : checkTreeNode 12 85 12 [1,9,0,8,0,6,7,4,0,3,2] [] [] t147088 = true := by
  dsimp only [t147088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179495_ok,t179496_ok,t179497_ok,t179498_ok]
  decide +kernel
def t147087 : CertTree := (.branch false t179491 [(2,t179492),(3,t179493),(8,t179494)])
theorem t147087_ok : checkTreeNode 12 85 12 [1,8,0,0,10,6,7,4,0,3,2] [] [] t147087 = true := by
  dsimp only [t147087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179491_ok,t179492_ok,t179493_ok,t179494_ok]
  decide +kernel
def t147086 : CertTree := (.branch false t179487 [(2,t179488),(4,t179489),(8,t179490)])
theorem t147086_ok : checkTreeNode 12 85 12 [1,8,0,10,0,6,7,4,0,3,2] [] [] t147086 = true := by
  dsimp only [t147086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179487_ok,t179488_ok,t179489_ok,t179490_ok]
  decide +kernel
def t147085 : CertTree := (.branch false t179483 [(3,t179484),(4,t179485),(8,t179486)])
theorem t147085_ok : checkTreeNode 12 85 12 [1,8,10,0,0,6,7,4,0,3,2] [] [] t147085 = true := by
  dsimp only [t147085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179483_ok,t179484_ok,t179485_ok,t179486_ok]
  decide +kernel
def t147084 : CertTree := (.advance 6 8 t179482)
theorem t147084_ok : checkTreeNode 12 85 12 [1,10,9,0,7,6,8,4,0,3,2] [] [] t147084 = true := by
  dsimp only [t147084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179482_ok]
  decide +kernel
def t147083 : CertTree := (.conflictDup 5 7 8 10)
theorem t147083_ok : checkTreeNode 12 85 12 [1,9,0,0,7,6,8,4,11,3,2] [] [] t147083 = true := by
  decide +kernel
def t147082 : CertTree := (.conflictDup 3 5 5 8)
theorem t147082_ok : checkTreeNode 12 85 12 [1,9,0,11,7,6,8,4,0,3,2] [] [] t147082 = true := by
  decide +kernel
def t147081 : CertTree := (.conflictDup 0 3 4 7)
theorem t147081_ok : checkTreeNode 12 85 12 [1,9,11,0,7,6,8,4,0,3,2] [] [] t147081 = true := by
  decide +kernel
def t147080 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147080_ok : checkTreeNode 12 85 12 [1,9,0,0,7,6,8,4,0,3,2] [11] [] t147080 = true := by
  decide +kernel
def t147079 : CertTree := (.branch false t179479 [(6,t179480),(8,t179481)])
theorem t147079_ok : checkTreeNode 12 85 12 [1,10,9,8,7,6,0,4,0,3,2] [] [] t147079 = true := by
  dsimp only [t147079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179479_ok,t179480_ok,t179481_ok]
  decide +kernel
def t147078 : CertTree := (.conflictDup 3 5 7 9)
theorem t147078_ok : checkTreeNode 12 85 12 [1,9,0,8,7,6,0,4,11,3,2] [] [] t147078 = true := by
  decide +kernel
def t147077 : CertTree := (.conflictDup 3 5 6 8)
theorem t147077_ok : checkTreeNode 12 85 12 [1,9,0,8,7,6,11,4,0,3,2] [] [] t147077 = true := by
  decide +kernel
def t147076 : CertTree := (.conflictDup 0 3 3 6)
theorem t147076_ok : checkTreeNode 12 85 12 [1,9,11,8,7,6,0,4,0,3,2] [] [] t147076 = true := by
  decide +kernel
def t147075 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147075_ok : checkTreeNode 12 85 12 [1,9,0,8,7,6,0,4,0,3,2] [11] [] t147075 = true := by
  decide +kernel
def t147074 : CertTree := (.branch false t179476 [(6,t179477),(8,t179478)])
theorem t147074_ok : checkTreeNode 12 85 12 [1,10,8,9,7,6,0,4,0,3,2] [] [] t147074 = true := by
  dsimp only [t147074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179476_ok,t179477_ok,t179478_ok]
  decide +kernel
def t147073 : CertTree := (.conflictDup 0 3 7 10)
theorem t147073_ok : checkTreeNode 12 85 12 [1,9,8,0,7,6,0,4,11,3,2] [] [] t147073 = true := by
  decide +kernel
def t147072 : CertTree := (.conflictDup 1 3 5 7)
theorem t147072_ok : checkTreeNode 12 85 12 [1,9,8,0,7,6,11,4,0,3,2] [] [] t147072 = true := by
  decide +kernel
def t147071 : CertTree := (.conflictDup 0 3 3 5)
theorem t147071_ok : checkTreeNode 12 85 12 [1,9,8,11,7,6,0,4,0,3,2] [] [] t147071 = true := by
  decide +kernel
def t147070 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t147070_ok : checkTreeNode 12 85 12 [1,9,8,0,7,6,0,4,0,3,2] [11] [] t147070 = true := by
  decide +kernel
def t147069 : CertTree := (.conflictDup 5 7 8 11)
theorem t147069_ok : checkTreeNode 12 85 12 [1,8,0,0,7,6,10,4,11,3,2] [] [] t147069 = true := by
  decide +kernel
def t147068 : CertTree := (.branch false t179473 [(2,t179474),(8,t179475)])
theorem t147068_ok : checkTreeNode 12 85 12 [1,8,0,11,7,6,10,4,0,3,2] [] [] t147068 = true := by
  dsimp only [t147068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179473_ok,t179474_ok,t179475_ok]
  decide +kernel
def t147067 : CertTree := (.conflictDup 0 3 5 8)
theorem t147067_ok : checkTreeNode 12 85 12 [1,8,11,0,7,6,10,4,0,3,2] [] [] t147067 = true := by
  decide +kernel
def t147066 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147066_ok : checkTreeNode 12 85 12 [1,8,0,0,7,6,10,4,0,3,2] [11] [] t147066 = true := by
  decide +kernel
def t147065 : CertTree := (.dual 4 [(1,p 0x2241cc24318818c2)] [])
theorem t147065_ok : checkTreeNode 12 85 12 [1,8,0,10,7,6,0,4,11,3,2] [] [] t147065 = true := by
  decide +kernel
def t147064 : CertTree := (.conflictDup 3 5 5 7)
theorem t147064_ok : checkTreeNode 12 85 12 [1,8,0,10,7,6,11,4,0,3,2] [] [] t147064 = true := by
  decide +kernel
def t147063 : CertTree := (.branch false t179470 [(6,t179471),(8,t179472)])
theorem t147063_ok : checkTreeNode 12 85 12 [1,8,11,10,7,6,0,4,0,3,2] [] [] t147063 = true := by
  dsimp only [t147063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179470_ok,t179471_ok,t179472_ok]
  decide +kernel
def t147062 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147062_ok : checkTreeNode 12 85 12 [1,8,0,10,7,6,0,4,0,3,2] [11] [] t147062 = true := by
  decide +kernel
def t147061 : CertTree := (.conflictDup 1 3 7 10)
theorem t147061_ok : checkTreeNode 12 85 12 [1,8,10,0,7,6,0,4,11,3,2] [] [] t147061 = true := by
  decide +kernel
def t147060 : CertTree := (.branch false t179467 [(3,t179468),(8,t179469)])
theorem t147060_ok : checkTreeNode 12 85 12 [1,8,10,0,7,6,11,4,0,3,2] [] [] t147060 = true := by
  dsimp only [t147060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179467_ok,t179468_ok,t179469_ok]
  decide +kernel
def t147059 : CertTree := (.conflictDup 1 3 3 5)
theorem t147059_ok : checkTreeNode 12 85 12 [1,8,10,11,7,6,0,4,0,3,2] [] [] t147059 = true := by
  decide +kernel
def t147058 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t147058_ok : checkTreeNode 12 85 12 [1,8,10,0,7,6,0,4,0,3,2] [11] [] t147058 = true := by
  decide +kernel
def t107191 : CertTree := (.branch false t147104 [(2,t147105),(3,t147106),(4,t147107),(8,t147108)])
theorem t107191_ok : checkTreeNode 12 85 11 [1,7,0,0,0,9,6,4,0,3,2] [] [] t107191 = true := by
  dsimp only [t107191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147104_ok,t147105_ok,t147106_ok,t147107_ok,t147108_ok]
  decide +kernel
def t107190 : CertTree := (.branch false t147099 [(2,t147100),(3,t147101),(5,t147102),(8,t147103)])
theorem t107190_ok : checkTreeNode 12 85 11 [1,7,0,0,9,0,6,4,0,3,2] [] [] t107190 = true := by
  dsimp only [t107190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147099_ok,t147100_ok,t147101_ok,t147102_ok,t147103_ok]
  decide +kernel
def t107189 : CertTree := (.branch false t147094 [(2,t147095),(4,t147096),(5,t147097),(8,t147098)])
theorem t107189_ok : checkTreeNode 12 85 11 [1,7,0,9,0,0,6,4,0,3,2] [] [] t107189 = true := by
  dsimp only [t107189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147094_ok,t147095_ok,t147096_ok,t147097_ok,t147098_ok]
  decide +kernel
def t107188 : CertTree := (.branch false t147089 [(3,t147090),(4,t147091),(5,t147092),(8,t147093)])
theorem t107188_ok : checkTreeNode 12 85 11 [1,7,9,0,0,0,6,4,0,3,2] [] [] t107188 = true := by
  dsimp only [t107188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147089_ok,t147090_ok,t147091_ok,t147092_ok,t147093_ok]
  decide +kernel
def t107187 : CertTree := (.conflictDup 5 7 8 10)
theorem t107187_ok : checkTreeNode 12 85 11 [1,0,9,0,8,6,7,4,10,3,2] [] [] t107187 = true := by
  decide +kernel
def t107186 : CertTree := (.dual 9998 [(833,p 0x5cb4a05a4e2d261a3082),(834,p 0xa1082)] [])
theorem t107186_ok : checkTreeNode 12 85 11 [1,0,9,10,8,6,7,4,0,3,2] [] [] t107186 = true := by
  decide +kernel
def t107185 : CertTree := (.conflictDup 0 2 6 8)
theorem t107185_ok : checkTreeNode 12 85 11 [1,10,9,0,8,6,7,4,0,3,2] [] [] t107185 = true := by
  decide +kernel
def t107184 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t107184_ok : checkTreeNode 12 85 11 [1,0,9,0,8,6,7,4,0,3,2] [10] [] t107184 = true := by
  decide +kernel
def t107183 : CertTree := (.advance 6 8 t147088)
theorem t107183_ok : checkTreeNode 12 85 11 [1,9,0,8,0,6,7,4,0,3,2] [] [] t107183 = true := by
  dsimp only [t107183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147088_ok]
  decide +kernel
def t107182 : CertTree := (.conflictDup 4 6 8 11)
theorem t107182_ok : checkTreeNode 12 85 11 [1,0,8,0,9,6,7,4,10,3,2] [] [] t107182 = true := by
  decide +kernel
def t107181 : CertTree := (.dual 9998 [(833,p 0x5cb4a05a4e2d261a3082),(834,p 0xa1082)] [])
theorem t107181_ok : checkTreeNode 12 85 11 [1,0,8,10,9,6,7,4,0,3,2] [] [] t107181 = true := by
  decide +kernel
def t107180 : CertTree := (.conflictDup 0 2 6 8)
theorem t107180_ok : checkTreeNode 12 85 11 [1,10,8,0,9,6,7,4,0,3,2] [] [] t107180 = true := by
  decide +kernel
def t107179 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t107179_ok : checkTreeNode 12 85 11 [1,0,8,0,9,6,7,4,0,3,2] [10] [] t107179 = true := by
  decide +kernel
def t107178 : CertTree := (.conflictDup 5 7 8 10)
theorem t107178_ok : checkTreeNode 12 85 11 [1,8,0,0,0,6,7,4,10,3,2] [] [] t107178 = true := by
  decide +kernel
def t107177 : CertTree := (.advance 6 8 t147087)
theorem t107177_ok : checkTreeNode 12 85 11 [1,8,0,0,10,6,7,4,0,3,2] [] [] t107177 = true := by
  dsimp only [t107177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147087_ok]
  decide +kernel
def t107176 : CertTree := (.advance 6 8 t147086)
theorem t107176_ok : checkTreeNode 12 85 11 [1,8,0,10,0,6,7,4,0,3,2] [] [] t107176 = true := by
  dsimp only [t107176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147086_ok]
  decide +kernel
def t107175 : CertTree := (.advance 6 8 t147085)
theorem t107175_ok : checkTreeNode 12 85 11 [1,8,10,0,0,6,7,4,0,3,2] [] [] t107175 = true := by
  dsimp only [t107175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147085_ok]
  decide +kernel
def t107174 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t107174_ok : checkTreeNode 12 85 11 [1,8,0,0,0,6,7,4,0,3,2] [10] [] t107174 = true := by
  decide +kernel
def t107173 : CertTree := (.conflictDup 4 6 8 10)
theorem t107173_ok : checkTreeNode 12 85 11 [1,0,9,0,7,6,8,4,10,3,2] [] [] t107173 = true := by
  decide +kernel
def t107172 : CertTree := (.dual 9998 [(833,p 0x5cb4a05a4e2d261a3082),(834,p 0xa1082)] [])
theorem t107172_ok : checkTreeNode 12 85 11 [1,0,9,10,7,6,8,4,0,3,2] [] [] t107172 = true := by
  decide +kernel
def t107171 : CertTree := (.advance 0 2 t147084)
theorem t107171_ok : checkTreeNode 12 85 11 [1,10,9,0,7,6,8,4,0,3,2] [] [] t107171 = true := by
  dsimp only [t107171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147084_ok]
  decide +kernel
def t107170 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t107170_ok : checkTreeNode 12 85 11 [1,0,9,0,7,6,8,4,0,3,2] [10] [] t107170 = true := by
  decide +kernel
def t107169 : CertTree := (.branch false t147080 [(2,t147081),(3,t147082),(8,t147083)])
theorem t107169_ok : checkTreeNode 12 85 11 [1,9,0,0,7,6,8,4,0,3,2] [] [] t107169 = true := by
  dsimp only [t107169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147080_ok,t147081_ok,t147082_ok,t147083_ok]
  decide +kernel
def t107168 : CertTree := (.conflictDup 3 5 8 11)
theorem t107168_ok : checkTreeNode 12 85 11 [1,0,9,8,7,6,0,4,10,3,2] [] [] t107168 = true := by
  decide +kernel
def t107167 : CertTree := (.dual 9998 [(833,p 0x5cb4a05a4e2d261a3082),(834,p 0xa1082)] [])
theorem t107167_ok : checkTreeNode 12 85 11 [1,0,9,8,7,6,10,4,0,3,2] [] [] t107167 = true := by
  decide +kernel
def t107166 : CertTree := (.advance 0 2 t147079)
theorem t107166_ok : checkTreeNode 12 85 11 [1,10,9,8,7,6,0,4,0,3,2] [] [] t107166 = true := by
  dsimp only [t107166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147079_ok]
  decide +kernel
def t107165 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t107165_ok : checkTreeNode 12 85 11 [1,0,9,8,7,6,0,4,0,3,2] [10] [] t107165 = true := by
  decide +kernel
def t107164 : CertTree := (.branch false t147075 [(2,t147076),(6,t147077),(8,t147078)])
theorem t107164_ok : checkTreeNode 12 85 11 [1,9,0,8,7,6,0,4,0,3,2] [] [] t107164 = true := by
  dsimp only [t107164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147075_ok,t147076_ok,t147077_ok,t147078_ok]
  decide +kernel
def t107163 : CertTree := (.conflictDup 4 6 8 10)
theorem t107163_ok : checkTreeNode 12 85 11 [1,0,8,9,7,6,0,4,10,3,2] [] [] t107163 = true := by
  decide +kernel
def t107162 : CertTree := (.conflictDup 3 5 5 7)
theorem t107162_ok : checkTreeNode 12 85 11 [1,0,8,9,7,6,10,4,0,3,2] [] [] t107162 = true := by
  decide +kernel
def t107161 : CertTree := (.advance 0 2 t147074)
theorem t107161_ok : checkTreeNode 12 85 11 [1,10,8,9,7,6,0,4,0,3,2] [] [] t107161 = true := by
  dsimp only [t107161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147074_ok]
  decide +kernel
def t107160 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t107160_ok : checkTreeNode 12 85 11 [1,0,8,9,7,6,0,4,0,3,2] [10] [] t107160 = true := by
  decide +kernel
def t107159 : CertTree := (.branch false t147070 [(3,t147071),(6,t147072),(8,t147073)])
theorem t107159_ok : checkTreeNode 12 85 11 [1,9,8,0,7,6,0,4,0,3,2] [] [] t107159 = true := by
  dsimp only [t107159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147070_ok,t147071_ok,t147072_ok,t147073_ok]
  decide +kernel
def t107158 : CertTree := (.conflictDup 4 6 8 10)
theorem t107158_ok : checkTreeNode 12 85 11 [1,8,0,0,7,6,0,4,10,3,2] [] [] t107158 = true := by
  decide +kernel
def t107157 : CertTree := (.branch false t147066 [(2,t147067),(3,t147068),(8,t147069)])
theorem t107157_ok : checkTreeNode 12 85 11 [1,8,0,0,7,6,10,4,0,3,2] [] [] t107157 = true := by
  dsimp only [t107157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147066_ok,t147067_ok,t147068_ok,t147069_ok]
  decide +kernel
def t107156 : CertTree := (.branch false t147062 [(2,t147063),(6,t147064),(8,t147065)])
theorem t107156_ok : checkTreeNode 12 85 11 [1,8,0,10,7,6,0,4,0,3,2] [] [] t107156 = true := by
  dsimp only [t107156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147062_ok,t147063_ok,t147064_ok,t147065_ok]
  decide +kernel
def t107155 : CertTree := (.branch false t147058 [(3,t147059),(6,t147060),(8,t147061)])
theorem t107155_ok : checkTreeNode 12 85 11 [1,8,10,0,7,6,0,4,0,3,2] [] [] t107155 = true := by
  dsimp only [t107155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147058_ok,t147059_ok,t147060_ok,t147061_ok]
  decide +kernel
def t107154 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107154_ok : checkTreeNode 12 85 11 [1,8,0,0,7,6,0,4,0,3,2] [10] [] t107154 = true := by
  decide +kernel
def t69042 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t69042_ok : checkTreeNode 12 85 10 [1,7,0,0,0,0,6,4,9,3,2] [] [] t69042 = true := by
  decide +kernel
def t69041 : CertTree := (.advance 6 8 t107191)
theorem t69041_ok : checkTreeNode 12 85 10 [1,7,0,0,0,9,6,4,0,3,2] [] [] t69041 = true := by
  dsimp only [t69041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107191_ok]
  decide +kernel
def t69040 : CertTree := (.advance 6 8 t107190)
theorem t69040_ok : checkTreeNode 12 85 10 [1,7,0,0,9,0,6,4,0,3,2] [] [] t69040 = true := by
  dsimp only [t69040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107190_ok]
  decide +kernel
def t69039 : CertTree := (.advance 6 8 t107189)
theorem t69039_ok : checkTreeNode 12 85 10 [1,7,0,9,0,0,6,4,0,3,2] [] [] t69039 = true := by
  dsimp only [t69039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107189_ok]
  decide +kernel
def t69038 : CertTree := (.advance 6 8 t107188)
theorem t69038_ok : checkTreeNode 12 85 10 [1,7,9,0,0,0,6,4,0,3,2] [] [] t69038 = true := by
  dsimp only [t69038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107188_ok]
  decide +kernel
def t69037 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t69037_ok : checkTreeNode 12 85 10 [1,7,0,0,0,0,6,4,0,3,2] [9] [] t69037 = true := by
  decide +kernel
def t69036 : CertTree := (.conflictDup 4 6 8 11)
theorem t69036_ok : checkTreeNode 12 85 10 [1,0,0,0,8,6,7,4,9,3,2] [] [] t69036 = true := by
  decide +kernel
def t69035 : CertTree := (.conflictDup 3 5 5 8)
theorem t69035_ok : checkTreeNode 12 85 10 [1,0,0,9,8,6,7,4,0,3,2] [] [] t69035 = true := by
  decide +kernel
def t69034 : CertTree := (.branch false t107184 [(1,t107185),(3,t107186),(8,t107187)])
theorem t69034_ok : checkTreeNode 12 85 10 [1,0,9,0,8,6,7,4,0,3,2] [] [] t69034 = true := by
  dsimp only [t69034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107184_ok,t107185_ok,t107186_ok,t107187_ok]
  decide +kernel
def t69033 : CertTree := (.dual 8 [(1,p 0x172d2814938d24318818c2),(4,p 0x1218c6)] [])
theorem t69033_ok : checkTreeNode 12 85 10 [1,9,0,0,8,6,7,4,0,3,2] [] [] t69033 = true := by
  decide +kernel
def t69032 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t69032_ok : checkTreeNode 12 85 10 [1,0,0,0,8,6,7,4,0,3,2] [9] [] t69032 = true := by
  decide +kernel
def t69031 : CertTree := (.conflictDup 5 7 7 9)
theorem t69031_ok : checkTreeNode 12 85 10 [1,0,0,8,0,6,7,4,9,3,2] [] [] t69031 = true := by
  decide +kernel
def t69030 : CertTree := (.conflictDup 3 5 5 8)
theorem t69030_ok : checkTreeNode 12 85 10 [1,0,0,8,9,6,7,4,0,3,2] [] [] t69030 = true := by
  decide +kernel
def t69029 : CertTree := (.conflictDup 2 4 5 8)
theorem t69029_ok : checkTreeNode 12 85 10 [1,0,9,8,0,6,7,4,0,3,2] [] [] t69029 = true := by
  decide +kernel
def t69028 : CertTree := (.advance 0 2 t107183)
theorem t69028_ok : checkTreeNode 12 85 10 [1,9,0,8,0,6,7,4,0,3,2] [] [] t69028 = true := by
  dsimp only [t69028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107183_ok]
  decide +kernel
def t69027 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t69027_ok : checkTreeNode 12 85 10 [1,0,0,8,0,6,7,4,0,3,2] [9] [] t69027 = true := by
  decide +kernel
def t69026 : CertTree := (.conflictDup 5 7 7 9)
theorem t69026_ok : checkTreeNode 12 85 10 [1,0,8,0,0,6,7,4,9,3,2] [] [] t69026 = true := by
  decide +kernel
def t69025 : CertTree := (.branch false t107179 [(1,t107180),(3,t107181),(8,t107182)])
theorem t69025_ok : checkTreeNode 12 85 10 [1,0,8,0,9,6,7,4,0,3,2] [] [] t69025 = true := by
  dsimp only [t69025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107179_ok,t107180_ok,t107181_ok,t107182_ok]
  decide +kernel
def t69024 : CertTree := (.conflictDup 2 4 5 8)
theorem t69024_ok : checkTreeNode 12 85 10 [1,0,8,9,0,6,7,4,0,3,2] [] [] t69024 = true := by
  decide +kernel
def t69023 : CertTree := (.conflictDup 1 3 5 8)
theorem t69023_ok : checkTreeNode 12 85 10 [1,9,8,0,0,6,7,4,0,3,2] [] [] t69023 = true := by
  decide +kernel
def t69022 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t69022_ok : checkTreeNode 12 85 10 [1,0,8,0,0,6,7,4,0,3,2] [9] [] t69022 = true := by
  decide +kernel
def t69021 : CertTree := (.branch false t107174 [(2,t107175),(3,t107176),(4,t107177),(8,t107178)])
theorem t69021_ok : checkTreeNode 12 85 10 [1,8,0,0,0,6,7,4,0,3,2] [] [] t69021 = true := by
  dsimp only [t69021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107174_ok,t107175_ok,t107176_ok,t107177_ok,t107178_ok]
  decide +kernel
def t69020 : CertTree := (.conflictDup 5 7 8 11)
theorem t69020_ok : checkTreeNode 12 85 10 [1,0,0,0,7,6,8,4,9,3,2] [] [] t69020 = true := by
  decide +kernel
def t69019 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t69019_ok : checkTreeNode 12 85 10 [1,0,0,9,7,6,8,4,0,3,2] [] [] t69019 = true := by
  decide +kernel
def t69018 : CertTree := (.branch false t107170 [(1,t107171),(3,t107172),(8,t107173)])
theorem t69018_ok : checkTreeNode 12 85 10 [1,0,9,0,7,6,8,4,0,3,2] [] [] t69018 = true := by
  dsimp only [t69018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107170_ok,t107171_ok,t107172_ok,t107173_ok]
  decide +kernel
def t69017 : CertTree := (.advance 0 2 t107169)
theorem t69017_ok : checkTreeNode 12 85 10 [1,9,0,0,7,6,8,4,0,3,2] [] [] t69017 = true := by
  dsimp only [t69017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107169_ok]
  decide +kernel
def t69016 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t69016_ok : checkTreeNode 12 85 10 [1,0,0,0,7,6,8,4,0,3,2] [9] [] t69016 = true := by
  decide +kernel
def t69015 : CertTree := (.conflictDup 4 6 7 9)
theorem t69015_ok : checkTreeNode 12 85 10 [1,0,0,8,7,6,0,4,9,3,2] [] [] t69015 = true := by
  decide +kernel
def t69014 : CertTree := (.conflictDup 4 6 6 8)
theorem t69014_ok : checkTreeNode 12 85 10 [1,0,0,8,7,6,9,4,0,3,2] [] [] t69014 = true := by
  decide +kernel
def t69013 : CertTree := (.branch false t107165 [(1,t107166),(6,t107167),(8,t107168)])
theorem t69013_ok : checkTreeNode 12 85 10 [1,0,9,8,7,6,0,4,0,3,2] [] [] t69013 = true := by
  dsimp only [t69013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107165_ok,t107166_ok,t107167_ok,t107168_ok]
  decide +kernel
def t69012 : CertTree := (.advance 0 2 t107164)
theorem t69012_ok : checkTreeNode 12 85 10 [1,9,0,8,7,6,0,4,0,3,2] [] [] t69012 = true := by
  dsimp only [t69012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107164_ok]
  decide +kernel
def t69011 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t69011_ok : checkTreeNode 12 85 10 [1,0,0,8,7,6,0,4,0,3,2] [9] [] t69011 = true := by
  decide +kernel
def t69010 : CertTree := (.conflictDup 4 6 7 9)
theorem t69010_ok : checkTreeNode 12 85 10 [1,0,8,0,7,6,0,4,9,3,2] [] [] t69010 = true := by
  decide +kernel
def t69009 : CertTree := (.conflictDup 4 6 6 8)
theorem t69009_ok : checkTreeNode 12 85 10 [1,0,8,0,7,6,9,4,0,3,2] [] [] t69009 = true := by
  decide +kernel
def t69008 : CertTree := (.branch false t107160 [(1,t107161),(6,t107162),(8,t107163)])
theorem t69008_ok : checkTreeNode 12 85 10 [1,0,8,9,7,6,0,4,0,3,2] [] [] t69008 = true := by
  dsimp only [t69008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107160_ok,t107161_ok,t107162_ok,t107163_ok]
  decide +kernel
def t69007 : CertTree := (.advance 0 2 t107159)
theorem t69007_ok : checkTreeNode 12 85 10 [1,9,8,0,7,6,0,4,0,3,2] [] [] t69007 = true := by
  dsimp only [t69007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107159_ok]
  decide +kernel
def t69006 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t69006_ok : checkTreeNode 12 85 10 [1,0,8,0,7,6,0,4,0,3,2] [9] [] t69006 = true := by
  decide +kernel
def t69005 : CertTree := (.branch false t107154 [(2,t107155),(3,t107156),(6,t107157),(8,t107158)])
theorem t69005_ok : checkTreeNode 12 85 10 [1,8,0,0,7,6,0,4,0,3,2] [] [] t69005 = true := by
  dsimp only [t69005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107154_ok,t107155_ok,t107156_ok,t107157_ok,t107158_ok]
  decide +kernel
def t36957 : CertTree := (.branch false t69037 [(2,t69038),(3,t69039),(4,t69040),(5,t69041),(8,t69042)])
theorem t36957_ok : checkTreeNode 12 85 9 [1,7,0,0,0,0,6,4,0,3,2] [] [] t36957 = true := by
  dsimp only [t36957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69037_ok,t69038_ok,t69039_ok,t69040_ok,t69041_ok,t69042_ok]
  decide +kernel
def t36956 : CertTree := (.conflictDup 5 7 8 11)
theorem t36956_ok : checkTreeNode 12 85 9 [1,0,0,0,0,6,7,4,8,3,2] [] [] t36956 = true := by
  decide +kernel
def t36955 : CertTree := (.branch false t69032 [(1,t69033),(2,t69034),(3,t69035),(8,t69036)])
theorem t36955_ok : checkTreeNode 12 85 9 [1,0,0,0,8,6,7,4,0,3,2] [] [] t36955 = true := by
  dsimp only [t36955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69032_ok,t69033_ok,t69034_ok,t69035_ok,t69036_ok]
  decide +kernel
def t36954 : CertTree := (.branch false t69027 [(1,t69028),(2,t69029),(4,t69030),(8,t69031)])
theorem t36954_ok : checkTreeNode 12 85 9 [1,0,0,8,0,6,7,4,0,3,2] [] [] t36954 = true := by
  dsimp only [t36954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69027_ok,t69028_ok,t69029_ok,t69030_ok,t69031_ok]
  decide +kernel
def t36953 : CertTree := (.branch false t69022 [(1,t69023),(3,t69024),(4,t69025),(8,t69026)])
theorem t36953_ok : checkTreeNode 12 85 9 [1,0,8,0,0,6,7,4,0,3,2] [] [] t36953 = true := by
  dsimp only [t36953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69022_ok,t69023_ok,t69024_ok,t69025_ok,t69026_ok]
  decide +kernel
def t36952 : CertTree := (.advance 0 2 t69021)
theorem t36952_ok : checkTreeNode 12 85 9 [1,8,0,0,0,6,7,4,0,3,2] [] [] t36952 = true := by
  dsimp only [t36952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69021_ok]
  decide +kernel
def t36951 : CertTree := (.dual 48 [(2,p 0x172d2816938949889e6962882),(1,p 0xb96940949c79a5922082),(2,p 0x5cb4a079a4922082),(3,p 0xb4a469638e1882),(1,p 0xb10840a1082)] [])
theorem t36951_ok : checkTreeNode 12 85 9 [1,0,0,0,0,6,7,4,0,3,2] [8] [] t36951 = true := by
  decide +kernel
def t36950 : CertTree := (.conflictDup 4 6 8 11)
theorem t36950_ok : checkTreeNode 12 85 9 [1,0,0,0,7,6,0,4,8,3,2] [] [] t36950 = true := by
  decide +kernel
def t36949 : CertTree := (.branch false t69016 [(1,t69017),(2,t69018),(3,t69019),(8,t69020)])
theorem t36949_ok : checkTreeNode 12 85 9 [1,0,0,0,7,6,8,4,0,3,2] [] [] t36949 = true := by
  dsimp only [t36949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69016_ok,t69017_ok,t69018_ok,t69019_ok,t69020_ok]
  decide +kernel
def t36948 : CertTree := (.branch false t69011 [(1,t69012),(2,t69013),(6,t69014),(8,t69015)])
theorem t36948_ok : checkTreeNode 12 85 9 [1,0,0,8,7,6,0,4,0,3,2] [] [] t36948 = true := by
  dsimp only [t36948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69011_ok,t69012_ok,t69013_ok,t69014_ok,t69015_ok]
  decide +kernel
def t36947 : CertTree := (.branch false t69006 [(1,t69007),(3,t69008),(6,t69009),(8,t69010)])
theorem t36947_ok : checkTreeNode 12 85 9 [1,0,8,0,7,6,0,4,0,3,2] [] [] t36947 = true := by
  dsimp only [t36947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69006_ok,t69007_ok,t69008_ok,t69009_ok,t69010_ok]
  decide +kernel
def t36946 : CertTree := (.advance 0 2 t69005)
theorem t36946_ok : checkTreeNode 12 85 9 [1,8,0,0,7,6,0,4,0,3,2] [] [] t36946 = true := by
  dsimp only [t36946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69005_ok]
  decide +kernel
def t36945 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t36945_ok : checkTreeNode 12 85 9 [1,0,0,0,7,6,0,4,0,3,2] [8] [] t36945 = true := by
  decide +kernel
def t18610 : CertTree := (.advance 0 2 t36957)
theorem t18610_ok : checkTreeNode 12 85 8 [1,7,0,0,0,0,6,4,0,3,2] [] [] t18610 = true := by
  dsimp only [t18610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36957_ok]
  decide +kernel
def t18609 : CertTree := (.dual 48 [(2,p 0x2e5a502d272689e6962882),(1,p 0x2e5a5025272279a5922082),(2,p 0x172d282279a4922082),(3,p 0x2d291e69638e1882),(1,p 0x34b10840a1082)] [])
theorem t18609_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,6,4,0,3,2] [7] [] t18609 = true := by
  decide +kernel
def t18608 : CertTree := (.dual 10001 [(1667,p 0x4c839869a48e1882),(833,p 0x3c739869a48e1882)] [])
theorem t18608_ok : checkTreeNode 12 85 8 [1,0,0,0,0,6,0,4,7,3,2] [] [] t18608 = true := by
  decide +kernel
def t18607 : CertTree := (.branch false t36951 [(1,t36952),(2,t36953),(3,t36954),(4,t36955),(8,t36956)])
theorem t18607_ok : checkTreeNode 12 85 8 [1,0,0,0,0,6,7,4,0,3,2] [] [] t18607 = true := by
  dsimp only [t18607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36951_ok,t36952_ok,t36953_ok,t36954_ok,t36955_ok,t36956_ok]
  decide +kernel
def t18606 : CertTree := (.branch false t36945 [(1,t36946),(2,t36947),(3,t36948),(6,t36949),(8,t36950)])
theorem t18606_ok : checkTreeNode 12 85 8 [1,0,0,0,7,6,0,4,0,3,2] [] [] t18606 = true := by
  dsimp only [t18606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36945_ok,t36946_ok,t36947_ok,t36948_ok,t36949_ok,t36950_ok]
  decide +kernel
end Pure12L85
