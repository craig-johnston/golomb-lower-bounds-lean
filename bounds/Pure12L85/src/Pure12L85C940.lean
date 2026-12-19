import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210979 : CertTree := (.conflictDup 5 8 8 11)
theorem t210979_ok : checkTreeNode 12 85 18 [1,6,9,11,13,8,4,10,17,2,3] [] [] t210979 = true := by
  decide +kernel
def t210978 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210978_ok : checkTreeNode 12 85 18 [1,6,9,11,13,8,4,10,0,2,3] [17] [] t210978 = true := by
  decide +kernel
def t210420 : CertTree := (.branch false t210978 [(8,t210979)])
theorem t210420_ok : checkTreeNode 12 85 17 [1,6,9,11,13,8,4,10,0,2,3] [] [] t210420 = true := by
  dsimp only [t210420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210978_ok,t210979_ok]
  decide +kernel
def t208892 : CertTree := (.conflictDup 0 3 8 10)
theorem t208892_ok : checkTreeNode 12 85 16 [1,6,10,14,11,8,4,9,15,2,3] [] [] t208892 = true := by
  decide +kernel
def t208891 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208891_ok : checkTreeNode 12 85 16 [1,6,10,14,11,8,4,9,0,2,3] [15] [] t208891 = true := by
  decide +kernel
def t208890 : CertTree := (.conflictDup 3 7 7 11)
theorem t208890_ok : checkTreeNode 12 85 16 [1,6,14,9,10,8,4,15,11,2,3] [] [] t208890 = true := by
  decide +kernel
def t208889 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208889_ok : checkTreeNode 12 85 16 [1,6,14,9,10,8,4,0,11,2,3] [15] [] t208889 = true := by
  decide +kernel
def t208888 : CertTree := (.advance 0 3 t210420)
theorem t208888_ok : checkTreeNode 12 85 16 [1,6,9,11,13,8,4,10,0,2,3] [] [] t208888 = true := by
  dsimp only [t208888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210420_ok]
  decide +kernel
def t203864 : CertTree := (.conflictDup 4 6 8 11)
theorem t203864_ok : checkTreeNode 12 85 15 [1,6,10,0,11,8,4,9,14,2,3] [] [] t203864 = true := by
  decide +kernel
def t203863 : CertTree := (.branch false t208891 [(8,t208892)])
theorem t203863_ok : checkTreeNode 12 85 15 [1,6,10,14,11,8,4,9,0,2,3] [] [] t203863 = true := by
  dsimp only [t203863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208891_ok,t208892_ok]
  decide +kernel
def t203862 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203862_ok : checkTreeNode 12 85 15 [1,6,10,0,11,8,4,9,0,2,3] [14] [] t203862 = true := by
  decide +kernel
def t203861 : CertTree := (.conflictDup 3 6 7 10)
theorem t203861_ok : checkTreeNode 12 85 15 [1,6,0,10,9,8,4,14,11,2,3] [] [] t203861 = true := by
  decide +kernel
def t203860 : CertTree := (.conflictDup 0 3 4 7)
theorem t203860_ok : checkTreeNode 12 85 15 [1,6,14,10,9,8,4,0,11,2,3] [] [] t203860 = true := by
  decide +kernel
def t203859 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203859_ok : checkTreeNode 12 85 15 [1,6,0,10,9,8,4,0,11,2,3] [14] [] t203859 = true := by
  decide +kernel
def t203858 : CertTree := (.conflictDup 3 6 7 10)
theorem t203858_ok : checkTreeNode 12 85 15 [1,6,0,9,10,8,4,14,11,2,3] [] [] t203858 = true := by
  decide +kernel
def t203857 : CertTree := (.branch false t208889 [(7,t208890)])
theorem t203857_ok : checkTreeNode 12 85 15 [1,6,14,9,10,8,4,0,11,2,3] [] [] t203857 = true := by
  dsimp only [t203857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208889_ok,t208890_ok]
  decide +kernel
def t203856 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203856_ok : checkTreeNode 12 85 15 [1,6,0,9,10,8,4,0,11,2,3] [14] [] t203856 = true := by
  decide +kernel
def t203855 : CertTree := (.advance 1 3 t208888)
theorem t203855_ok : checkTreeNode 12 85 15 [1,6,9,11,13,8,4,10,0,2,3] [] [] t203855 = true := by
  dsimp only [t203855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208888_ok]
  decide +kernel
def t203854 : CertTree := (.conflictDup 0 3 8 10)
theorem t203854_ok : checkTreeNode 12 85 15 [1,6,9,11,10,8,4,13,14,2,3] [] [] t203854 = true := by
  decide +kernel
def t203853 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203853_ok : checkTreeNode 12 85 15 [1,6,9,11,10,8,4,13,0,2,3] [14] [] t203853 = true := by
  decide +kernel
def t203852 : CertTree := (.conflictDup 4 6 8 11)
theorem t203852_ok : checkTreeNode 12 85 15 [1,6,10,12,8,11,4,9,14,2,3] [] [] t203852 = true := by
  decide +kernel
def t203851 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203851_ok : checkTreeNode 12 85 15 [1,6,10,12,8,11,4,9,0,2,3] [14] [] t203851 = true := by
  decide +kernel
def t203850 : CertTree := (.conflictDup 3 6 6 9)
theorem t203850_ok : checkTreeNode 12 85 15 [1,6,0,11,8,9,4,14,10,2,3] [] [] t203850 = true := by
  decide +kernel
def t203849 : CertTree := (.conflictDup 0 3 4 7)
theorem t203849_ok : checkTreeNode 12 85 15 [1,6,14,11,8,9,4,0,10,2,3] [] [] t203849 = true := by
  decide +kernel
def t203848 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203848_ok : checkTreeNode 12 85 15 [1,6,0,11,8,9,4,0,10,2,3] [14] [] t203848 = true := by
  decide +kernel
def t191715 : CertTree := (.branch false t203862 [(3,t203863),(8,t203864)])
theorem t191715_ok : checkTreeNode 12 85 14 [1,6,10,0,11,8,4,9,0,2,3] [] [] t191715 = true := by
  dsimp only [t191715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203862_ok,t203863_ok,t203864_ok]
  decide +kernel
def t191714 : CertTree := (.conflictDup 3 6 7 11)
theorem t191714_ok : checkTreeNode 12 85 14 [1,6,0,11,9,8,4,10,13,2,3] [] [] t191714 = true := by
  decide +kernel
def t191713 : CertTree := (.conflictDup 0 4 4 8)
theorem t191713_ok : checkTreeNode 12 85 14 [1,6,13,11,9,8,4,10,0,2,3] [] [] t191713 = true := by
  decide +kernel
def t191712 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191712_ok : checkTreeNode 12 85 14 [1,6,0,11,9,8,4,10,0,2,3] [13] [] t191712 = true := by
  decide +kernel
def t191711 : CertTree := (.branch false t203859 [(2,t203860),(7,t203861)])
theorem t191711_ok : checkTreeNode 12 85 14 [1,6,0,10,9,8,4,0,11,2,3] [] [] t191711 = true := by
  dsimp only [t191711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203859_ok,t203860_ok,t203861_ok]
  decide +kernel
def t191710 : CertTree := (.conflictDup 6 8 8 10)
theorem t191710_ok : checkTreeNode 12 85 14 [1,6,0,10,9,8,4,11,13,2,3] [] [] t191710 = true := by
  decide +kernel
def t191709 : CertTree := (.conflictDup 2 4 5 8)
theorem t191709_ok : checkTreeNode 12 85 14 [1,6,13,10,9,8,4,11,0,2,3] [] [] t191709 = true := by
  decide +kernel
def t191708 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191708_ok : checkTreeNode 12 85 14 [1,6,0,10,9,8,4,11,0,2,3] [13] [] t191708 = true := by
  decide +kernel
def t191707 : CertTree := (.conflictDup 3 6 7 11)
theorem t191707_ok : checkTreeNode 12 85 14 [1,6,0,9,11,8,4,10,13,2,3] [] [] t191707 = true := by
  decide +kernel
def t191706 : CertTree := (.conflictDup 2 4 5 8)
theorem t191706_ok : checkTreeNode 12 85 14 [1,6,13,9,11,8,4,10,0,2,3] [] [] t191706 = true := by
  decide +kernel
def t191705 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191705_ok : checkTreeNode 12 85 14 [1,6,0,9,11,8,4,10,0,2,3] [13] [] t191705 = true := by
  decide +kernel
def t191704 : CertTree := (.conflictDup 0 3 8 11)
theorem t191704_ok : checkTreeNode 12 85 14 [1,6,11,9,0,8,4,10,13,2,3] [] [] t191704 = true := by
  decide +kernel
def t191703 : CertTree := (.conflictDup 3 5 5 8)
theorem t191703_ok : checkTreeNode 12 85 14 [1,6,11,9,13,8,4,10,0,2,3] [] [] t191703 = true := by
  decide +kernel
def t191702 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191702_ok : checkTreeNode 12 85 14 [1,6,11,9,0,8,4,10,0,2,3] [13] [] t191702 = true := by
  decide +kernel
def t191701 : CertTree := (.branch false t203856 [(2,t203857),(7,t203858)])
theorem t191701_ok : checkTreeNode 12 85 14 [1,6,0,9,10,8,4,0,11,2,3] [] [] t191701 = true := by
  dsimp only [t191701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203856_ok,t203857_ok,t203858_ok]
  decide +kernel
def t191700 : CertTree := (.conflictDup 4 6 8 11)
theorem t191700_ok : checkTreeNode 12 85 14 [1,6,0,9,10,8,4,11,13,2,3] [] [] t191700 = true := by
  decide +kernel
def t191699 : CertTree := (.conflictDup 2 4 4 7)
theorem t191699_ok : checkTreeNode 12 85 14 [1,6,13,9,10,8,4,11,0,2,3] [] [] t191699 = true := by
  decide +kernel
def t191698 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191698_ok : checkTreeNode 12 85 14 [1,6,0,9,10,8,4,11,0,2,3] [13] [] t191698 = true := by
  decide +kernel
def t191697 : CertTree := (.conflictDup 6 8 8 10)
theorem t191697_ok : checkTreeNode 12 85 14 [1,6,10,9,0,8,4,11,13,2,3] [] [] t191697 = true := by
  decide +kernel
def t191696 : CertTree := (.conflictDup 1 4 4 7)
theorem t191696_ok : checkTreeNode 12 85 14 [1,6,10,9,13,8,4,11,0,2,3] [] [] t191696 = true := by
  decide +kernel
def t191695 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191695_ok : checkTreeNode 12 85 14 [1,6,10,9,0,8,4,11,0,2,3] [13] [] t191695 = true := by
  decide +kernel
def t191694 : CertTree := (.conflictDup 1 3 8 10)
theorem t191694_ok : checkTreeNode 12 85 14 [1,6,9,0,11,8,4,10,13,2,3] [] [] t191694 = true := by
  decide +kernel
def t191693 : CertTree := (.conflictDup 2 4 5 8)
theorem t191693_ok : checkTreeNode 12 85 14 [1,6,9,13,11,8,4,10,0,2,3] [] [] t191693 = true := by
  decide +kernel
def t191692 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191692_ok : checkTreeNode 12 85 14 [1,6,9,0,11,8,4,10,0,2,3] [13] [] t191692 = true := by
  decide +kernel
def t191691 : CertTree := (.conflictDup 1 3 8 10)
theorem t191691_ok : checkTreeNode 12 85 14 [1,6,9,11,0,8,4,10,13,2,3] [] [] t191691 = true := by
  decide +kernel
def t191690 : CertTree := (.advance 6 8 t203855)
theorem t191690_ok : checkTreeNode 12 85 14 [1,6,9,11,13,8,4,10,0,2,3] [] [] t191690 = true := by
  dsimp only [t191690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203855_ok]
  decide +kernel
def t191689 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191689_ok : checkTreeNode 12 85 14 [1,6,9,11,0,8,4,10,0,2,3] [13] [] t191689 = true := by
  decide +kernel
def t191688 : CertTree := (.conflictDup 4 6 8 11)
theorem t191688_ok : checkTreeNode 12 85 14 [1,6,9,11,10,8,4,0,13,2,3] [] [] t191688 = true := by
  decide +kernel
def t191687 : CertTree := (.branch false t203853 [(8,t203854)])
theorem t191687_ok : checkTreeNode 12 85 14 [1,6,9,11,10,8,4,13,0,2,3] [] [] t191687 = true := by
  dsimp only [t191687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203853_ok,t203854_ok]
  decide +kernel
def t191686 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t191686_ok : checkTreeNode 12 85 14 [1,6,9,11,10,8,4,0,0,2,3] [13] [] t191686 = true := by
  decide +kernel
def t191685 : CertTree := (.conflictDup 4 6 7 9)
theorem t191685_ok : checkTreeNode 12 85 14 [1,6,0,10,8,13,4,12,9,2,3] [] [] t191685 = true := by
  decide +kernel
def t191684 : CertTree := (.conflictDup 2 4 7 10)
theorem t191684_ok : checkTreeNode 12 85 14 [1,6,13,10,8,0,4,12,9,2,3] [] [] t191684 = true := by
  decide +kernel
def t191683 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191683_ok : checkTreeNode 12 85 14 [1,6,0,10,8,0,4,12,9,2,3] [13] [] t191683 = true := by
  decide +kernel
def t191682 : CertTree := (.conflictDup 4 7 7 10)
theorem t191682_ok : checkTreeNode 12 85 14 [1,6,0,10,8,12,4,13,9,2,3] [] [] t191682 = true := by
  decide +kernel
def t191681 : CertTree := (.conflictDup 0 3 4 6)
theorem t191681_ok : checkTreeNode 12 85 14 [1,6,13,10,8,12,4,0,9,2,3] [] [] t191681 = true := by
  decide +kernel
def t191680 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t191680_ok : checkTreeNode 12 85 14 [1,6,0,10,8,12,4,0,9,2,3] [13] [] t191680 = true := by
  decide +kernel
def t191679 : CertTree := (.conflictDup 2 4 7 9)
theorem t191679_ok : checkTreeNode 12 85 14 [1,6,10,12,8,0,4,13,9,2,3] [] [] t191679 = true := by
  decide +kernel
def t191678 : CertTree := (.conflictDup 0 3 5 7)
theorem t191678_ok : checkTreeNode 12 85 14 [1,6,10,12,8,13,4,0,9,2,3] [] [] t191678 = true := by
  decide +kernel
def t191677 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t191677_ok : checkTreeNode 12 85 14 [1,6,10,12,8,0,4,0,9,2,3] [13] [] t191677 = true := by
  decide +kernel
def t191676 : CertTree := (.branch false t203851 [(8,t203852)])
theorem t191676_ok : checkTreeNode 12 85 14 [1,6,10,12,8,11,4,9,0,2,3] [] [] t191676 = true := by
  dsimp only [t191676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203851_ok,t203852_ok]
  decide +kernel
def t191675 : CertTree := (.branch false t203848 [(2,t203849),(7,t203850)])
theorem t191675_ok : checkTreeNode 12 85 14 [1,6,0,11,8,9,4,0,10,2,3] [] [] t191675 = true := by
  dsimp only [t191675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203848_ok,t203849_ok,t203850_ok]
  decide +kernel
def t167454 : CertTree := (.advance 6 8 t191715)
theorem t167454_ok : checkTreeNode 12 85 13 [1,6,10,0,11,8,4,9,0,2,3] [] [] t167454 = true := by
  dsimp only [t167454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191715_ok]
  decide +kernel
def t167453 : CertTree := (.branch false t191712 [(2,t191713),(8,t191714)])
theorem t167453_ok : checkTreeNode 12 85 13 [1,6,0,11,9,8,4,10,0,2,3] [] [] t167453 = true := by
  dsimp only [t167453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191712_ok,t191713_ok,t191714_ok]
  decide +kernel
def t167452 : CertTree := (.advance 8 10 t191711)
theorem t167452_ok : checkTreeNode 12 85 13 [1,6,0,10,9,8,4,0,11,2,3] [] [] t167452 = true := by
  dsimp only [t167452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191711_ok]
  decide +kernel
def t167451 : CertTree := (.branch false t191708 [(2,t191709),(8,t191710)])
theorem t167451_ok : checkTreeNode 12 85 13 [1,6,0,10,9,8,4,11,0,2,3] [] [] t167451 = true := by
  dsimp only [t167451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191708_ok,t191709_ok,t191710_ok]
  decide +kernel
def t167450 : CertTree := (.branch false t191705 [(2,t191706),(8,t191707)])
theorem t167450_ok : checkTreeNode 12 85 13 [1,6,0,9,11,8,4,10,0,2,3] [] [] t167450 = true := by
  dsimp only [t167450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191705_ok,t191706_ok,t191707_ok]
  decide +kernel
def t167449 : CertTree := (.branch false t191702 [(4,t191703),(8,t191704)])
theorem t167449_ok : checkTreeNode 12 85 13 [1,6,11,9,0,8,4,10,0,2,3] [] [] t167449 = true := by
  dsimp only [t167449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191702_ok,t191703_ok,t191704_ok]
  decide +kernel
def t167448 : CertTree := (.advance 8 10 t191701)
theorem t167448_ok : checkTreeNode 12 85 13 [1,6,0,9,10,8,4,0,11,2,3] [] [] t167448 = true := by
  dsimp only [t167448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191701_ok]
  decide +kernel
def t167447 : CertTree := (.branch false t191698 [(2,t191699),(8,t191700)])
theorem t167447_ok : checkTreeNode 12 85 13 [1,6,0,9,10,8,4,11,0,2,3] [] [] t167447 = true := by
  dsimp only [t167447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191698_ok,t191699_ok,t191700_ok]
  decide +kernel
def t167446 : CertTree := (.branch false t191695 [(4,t191696),(8,t191697)])
theorem t167446_ok : checkTreeNode 12 85 13 [1,6,10,9,0,8,4,11,0,2,3] [] [] t167446 = true := by
  dsimp only [t167446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191695_ok,t191696_ok,t191697_ok]
  decide +kernel
def t167445 : CertTree := (.branch false t191692 [(3,t191693),(8,t191694)])
theorem t167445_ok : checkTreeNode 12 85 13 [1,6,9,0,11,8,4,10,0,2,3] [] [] t167445 = true := by
  dsimp only [t167445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191692_ok,t191693_ok,t191694_ok]
  decide +kernel
def t167444 : CertTree := (.branch false t191689 [(4,t191690),(8,t191691)])
theorem t167444_ok : checkTreeNode 12 85 13 [1,6,9,11,0,8,4,10,0,2,3] [] [] t167444 = true := by
  dsimp only [t167444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191689_ok,t191690_ok,t191691_ok]
  decide +kernel
def t167443 : CertTree := (.branch false t191686 [(7,t191687),(8,t191688)])
theorem t167443_ok : checkTreeNode 12 85 13 [1,6,9,11,10,8,4,0,0,2,3] [] [] t167443 = true := by
  dsimp only [t167443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191686_ok,t191687_ok,t191688_ok]
  decide +kernel
def t167442 : CertTree := (.branch false t191683 [(2,t191684),(5,t191685)])
theorem t167442_ok : checkTreeNode 12 85 13 [1,6,0,10,8,0,4,12,9,2,3] [] [] t167442 = true := by
  dsimp only [t167442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191683_ok,t191684_ok,t191685_ok]
  decide +kernel
def t167441 : CertTree := (.branch false t191680 [(2,t191681),(7,t191682)])
theorem t167441_ok : checkTreeNode 12 85 13 [1,6,0,10,8,12,4,0,9,2,3] [] [] t167441 = true := by
  dsimp only [t167441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191680_ok,t191681_ok,t191682_ok]
  decide +kernel
def t167440 : CertTree := (.conflictDup 1 3 3 5)
theorem t167440_ok : checkTreeNode 12 85 13 [1,6,12,10,8,0,4,0,9,2,3] [] [] t167440 = true := by
  decide +kernel
def t167439 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t167439_ok : checkTreeNode 12 85 13 [1,6,0,10,8,0,4,0,9,2,3] [12] [] t167439 = true := by
  decide +kernel
def t167438 : CertTree := (.conflictDup 1 3 6 8)
theorem t167438_ok : checkTreeNode 12 85 13 [1,6,10,0,8,0,4,12,9,2,3] [] [] t167438 = true := by
  decide +kernel
def t167437 : CertTree := (.conflictDup 1 3 5 7)
theorem t167437_ok : checkTreeNode 12 85 13 [1,6,10,0,8,12,4,0,9,2,3] [] [] t167437 = true := by
  decide +kernel
def t167436 : CertTree := (.branch false t191677 [(5,t191678),(7,t191679)])
theorem t167436_ok : checkTreeNode 12 85 13 [1,6,10,12,8,0,4,0,9,2,3] [] [] t167436 = true := by
  dsimp only [t167436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191677_ok,t191678_ok,t191679_ok]
  decide +kernel
def t167435 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t167435_ok : checkTreeNode 12 85 13 [1,6,10,0,8,0,4,0,9,2,3] [12] [] t167435 = true := by
  decide +kernel
def t167434 : CertTree := (.conflictDup 5 7 8 10)
theorem t167434_ok : checkTreeNode 12 85 13 [1,6,0,11,8,10,4,9,12,2,3] [] [] t167434 = true := by
  decide +kernel
def t167433 : CertTree := (.conflictDup 2 4 5 8)
theorem t167433_ok : checkTreeNode 12 85 13 [1,6,12,11,8,10,4,9,0,2,3] [] [] t167433 = true := by
  decide +kernel
def t167432 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167432_ok : checkTreeNode 12 85 13 [1,6,0,11,8,10,4,9,0,2,3] [12] [] t167432 = true := by
  decide +kernel
def t167431 : CertTree := (.conflictDup 4 7 7 10)
theorem t167431_ok : checkTreeNode 12 85 13 [1,6,0,10,8,11,4,9,12,2,3] [] [] t167431 = true := by
  decide +kernel
def t167430 : CertTree := (.conflictDup 0 3 4 6)
theorem t167430_ok : checkTreeNode 12 85 13 [1,6,12,10,8,11,4,9,0,2,3] [] [] t167430 = true := by
  decide +kernel
def t167429 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167429_ok : checkTreeNode 12 85 13 [1,6,0,10,8,11,4,9,0,2,3] [12] [] t167429 = true := by
  decide +kernel
def t167428 : CertTree := (.conflictDup 0 3 8 11)
theorem t167428_ok : checkTreeNode 12 85 13 [1,6,10,0,8,11,4,9,12,2,3] [] [] t167428 = true := by
  decide +kernel
def t167427 : CertTree := (.advance 6 8 t191676)
theorem t167427_ok : checkTreeNode 12 85 13 [1,6,10,12,8,11,4,9,0,2,3] [] [] t167427 = true := by
  dsimp only [t167427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191676_ok]
  decide +kernel
def t167426 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t167426_ok : checkTreeNode 12 85 13 [1,6,10,0,8,11,4,9,0,2,3] [12] [] t167426 = true := by
  decide +kernel
def t167425 : CertTree := (.conflictDup 0 3 8 11)
theorem t167425_ok : checkTreeNode 12 85 13 [1,6,10,11,8,0,4,9,12,2,3] [] [] t167425 = true := by
  decide +kernel
def t167424 : CertTree := (.conflictDup 1 3 5 7)
theorem t167424_ok : checkTreeNode 12 85 13 [1,6,10,11,8,12,4,9,0,2,3] [] [] t167424 = true := by
  decide +kernel
def t167423 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167423_ok : checkTreeNode 12 85 13 [1,6,10,11,8,0,4,9,0,2,3] [12] [] t167423 = true := by
  decide +kernel
def t167422 : CertTree := (.advance 5 7 t191675)
theorem t167422_ok : checkTreeNode 12 85 13 [1,6,0,11,8,9,4,0,10,2,3] [] [] t167422 = true := by
  dsimp only [t167422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191675_ok]
  decide +kernel
def t167421 : CertTree := (.conflictDup 4 6 8 11)
theorem t167421_ok : checkTreeNode 12 85 13 [1,6,0,11,8,9,4,10,12,2,3] [] [] t167421 = true := by
  decide +kernel
def t167420 : CertTree := (.conflictDup 2 4 5 8)
theorem t167420_ok : checkTreeNode 12 85 13 [1,6,12,11,8,9,4,10,0,2,3] [] [] t167420 = true := by
  decide +kernel
def t167419 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167419_ok : checkTreeNode 12 85 13 [1,6,0,11,8,9,4,10,0,2,3] [12] [] t167419 = true := by
  decide +kernel
def t167418 : CertTree := (.conflictDup 4 6 8 11)
theorem t167418_ok : checkTreeNode 12 85 13 [1,6,0,10,8,9,4,11,12,2,3] [] [] t167418 = true := by
  decide +kernel
def t167417 : CertTree := (.conflictDup 1 3 3 5)
theorem t167417_ok : checkTreeNode 12 85 13 [1,6,12,10,8,9,4,11,0,2,3] [] [] t167417 = true := by
  decide +kernel
def t167416 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167416_ok : checkTreeNode 12 85 13 [1,6,0,10,8,9,4,11,0,2,3] [12] [] t167416 = true := by
  decide +kernel
def t167415 : CertTree := (.conflictDup 5 7 8 11)
theorem t167415_ok : checkTreeNode 12 85 13 [1,6,0,9,8,12,4,10,11,2,3] [] [] t167415 = true := by
  decide +kernel
def t167414 : CertTree := (.conflictDup 2 4 7 9)
theorem t167414_ok : checkTreeNode 12 85 13 [1,6,12,9,8,0,4,10,11,2,3] [] [] t167414 = true := by
  decide +kernel
def t167413 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t167413_ok : checkTreeNode 12 85 13 [1,6,0,9,8,0,4,10,11,2,3] [12] [] t167413 = true := by
  decide +kernel
def t167412 : CertTree := (.conflictDup 3 5 8 11)
theorem t167412_ok : checkTreeNode 12 85 13 [1,6,0,9,8,11,4,10,12,2,3] [] [] t167412 = true := by
  decide +kernel
def t167411 : CertTree := (.conflictDup 0 3 4 6)
theorem t167411_ok : checkTreeNode 12 85 13 [1,6,12,9,8,11,4,10,0,2,3] [] [] t167411 = true := by
  decide +kernel
def t167410 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167410_ok : checkTreeNode 12 85 13 [1,6,0,9,8,11,4,10,0,2,3] [12] [] t167410 = true := by
  decide +kernel
def t167409 : CertTree := (.conflictDup 6 8 8 11)
theorem t167409_ok : checkTreeNode 12 85 13 [1,6,0,9,8,10,4,12,11,2,3] [] [] t167409 = true := by
  decide +kernel
def t167408 : CertTree := (.conflictDup 1 3 4 6)
theorem t167408_ok : checkTreeNode 12 85 13 [1,6,12,9,8,10,4,0,11,2,3] [] [] t167408 = true := by
  decide +kernel
def t167407 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t167407_ok : checkTreeNode 12 85 13 [1,6,0,9,8,10,4,0,11,2,3] [12] [] t167407 = true := by
  decide +kernel
def t167406 : CertTree := (.conflictDup 3 5 8 11)
theorem t167406_ok : checkTreeNode 12 85 13 [1,6,0,9,8,10,4,11,12,2,3] [] [] t167406 = true := by
  decide +kernel
def t167405 : CertTree := (.conflictDup 1 3 4 6)
theorem t167405_ok : checkTreeNode 12 85 13 [1,6,12,9,8,10,4,11,0,2,3] [] [] t167405 = true := by
  decide +kernel
def t167404 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167404_ok : checkTreeNode 12 85 13 [1,6,0,9,8,10,4,11,0,2,3] [12] [] t167404 = true := by
  decide +kernel
def t167403 : CertTree := (.conflictDup 6 8 8 10)
theorem t167403_ok : checkTreeNode 12 85 13 [1,6,9,11,8,0,4,10,12,2,3] [] [] t167403 = true := by
  decide +kernel
def t167402 : CertTree := (.conflictDup 1 4 5 8)
theorem t167402_ok : checkTreeNode 12 85 13 [1,6,9,11,8,12,4,10,0,2,3] [] [] t167402 = true := by
  decide +kernel
def t167401 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167401_ok : checkTreeNode 12 85 13 [1,6,9,11,8,0,4,10,0,2,3] [12] [] t167401 = true := by
  decide +kernel
def t167400 : CertTree := (.conflictDup 5 7 8 10)
theorem t167400_ok : checkTreeNode 12 85 13 [1,6,9,11,8,10,4,0,12,2,3] [] [] t167400 = true := by
  decide +kernel
def t167399 : CertTree := (.conflictDup 0 3 6 8)
theorem t167399_ok : checkTreeNode 12 85 13 [1,6,9,11,8,10,4,12,0,2,3] [] [] t167399 = true := by
  decide +kernel
def t167398 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t167398_ok : checkTreeNode 12 85 13 [1,6,9,11,8,10,4,0,0,2,3] [12] [] t167398 = true := by
  decide +kernel
def t131779 : CertTree := (.conflictDup 6 8 8 10)
theorem t131779_ok : checkTreeNode 12 85 12 [1,6,0,0,10,8,4,9,11,2,3] [] [] t131779 = true := by
  decide +kernel
def t131778 : CertTree := (.conflictDup 3 5 5 8)
theorem t131778_ok : checkTreeNode 12 85 12 [1,6,0,11,10,8,4,9,0,2,3] [] [] t131778 = true := by
  decide +kernel
def t131777 : CertTree := (.conflictDup 0 3 4 6)
theorem t131777_ok : checkTreeNode 12 85 12 [1,6,11,0,10,8,4,9,0,2,3] [] [] t131777 = true := by
  decide +kernel
def t131776 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131776_ok : checkTreeNode 12 85 12 [1,6,0,0,10,8,4,9,0,2,3] [11] [] t131776 = true := by
  decide +kernel
def t131775 : CertTree := (.conflictDup 6 8 8 10)
theorem t131775_ok : checkTreeNode 12 85 12 [1,6,0,10,0,8,4,9,11,2,3] [] [] t131775 = true := by
  decide +kernel
def t131774 : CertTree := (.conflictDup 3 5 5 8)
theorem t131774_ok : checkTreeNode 12 85 12 [1,6,0,10,11,8,4,9,0,2,3] [] [] t131774 = true := by
  decide +kernel
def t131773 : CertTree := (.conflictDup 2 4 5 8)
theorem t131773_ok : checkTreeNode 12 85 12 [1,6,11,10,0,8,4,9,0,2,3] [] [] t131773 = true := by
  decide +kernel
def t131772 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131772_ok : checkTreeNode 12 85 12 [1,6,0,10,0,8,4,9,0,2,3] [11] [] t131772 = true := by
  decide +kernel
def t131771 : CertTree := (.conflictDup 1 3 8 11)
theorem t131771_ok : checkTreeNode 12 85 12 [1,6,10,0,0,8,4,9,11,2,3] [] [] t131771 = true := by
  decide +kernel
def t131770 : CertTree := (.advance 5 7 t167454)
theorem t131770_ok : checkTreeNode 12 85 12 [1,6,10,0,11,8,4,9,0,2,3] [] [] t131770 = true := by
  dsimp only [t131770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167454_ok]
  decide +kernel
def t131769 : CertTree := (.conflictDup 2 4 5 8)
theorem t131769_ok : checkTreeNode 12 85 12 [1,6,10,11,0,8,4,9,0,2,3] [] [] t131769 = true := by
  decide +kernel
def t131768 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t131768_ok : checkTreeNode 12 85 12 [1,6,10,0,0,8,4,9,0,2,3] [11] [] t131768 = true := by
  decide +kernel
def t131767 : CertTree := (.conflictDup 4 7 7 9)
theorem t131767_ok : checkTreeNode 12 85 12 [1,6,0,0,9,8,4,10,11,2,3] [] [] t131767 = true := by
  decide +kernel
def t131766 : CertTree := (.advance 5 7 t167453)
theorem t131766_ok : checkTreeNode 12 85 12 [1,6,0,11,9,8,4,10,0,2,3] [] [] t131766 = true := by
  dsimp only [t131766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167453_ok]
  decide +kernel
def t131765 : CertTree := (.conflictDup 1 3 4 6)
theorem t131765_ok : checkTreeNode 12 85 12 [1,6,11,0,9,8,4,10,0,2,3] [] [] t131765 = true := by
  decide +kernel
def t131764 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131764_ok : checkTreeNode 12 85 12 [1,6,0,0,9,8,4,10,0,2,3] [11] [] t131764 = true := by
  decide +kernel
def t131763 : CertTree := (.advance 5 7 t167452)
theorem t131763_ok : checkTreeNode 12 85 12 [1,6,0,10,9,8,4,0,11,2,3] [] [] t131763 = true := by
  dsimp only [t131763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167452_ok]
  decide +kernel
def t131762 : CertTree := (.advance 5 7 t167451)
theorem t131762_ok : checkTreeNode 12 85 12 [1,6,0,10,9,8,4,11,0,2,3] [] [] t131762 = true := by
  dsimp only [t131762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167451_ok]
  decide +kernel
def t131761 : CertTree := (.conflictDup 2 4 4 7)
theorem t131761_ok : checkTreeNode 12 85 12 [1,6,11,10,9,8,4,0,0,2,3] [] [] t131761 = true := by
  decide +kernel
def t131760 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131760_ok : checkTreeNode 12 85 12 [1,6,0,10,9,8,4,0,0,2,3] [11] [] t131760 = true := by
  decide +kernel
def t131759 : CertTree := (.dual 9998 [(833,p 0x2239482c418820c2),(3334,p 0x529418c6)] [])
theorem t131759_ok : checkTreeNode 12 85 12 [1,6,0,9,0,8,4,10,11,2,3] [] [] t131759 = true := by
  decide +kernel
def t131758 : CertTree := (.advance 5 7 t167450)
theorem t131758_ok : checkTreeNode 12 85 12 [1,6,0,9,11,8,4,10,0,2,3] [] [] t131758 = true := by
  dsimp only [t131758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167450_ok]
  decide +kernel
def t131757 : CertTree := (.advance 5 7 t167449)
theorem t131757_ok : checkTreeNode 12 85 12 [1,6,11,9,0,8,4,10,0,2,3] [] [] t131757 = true := by
  dsimp only [t131757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167449_ok]
  decide +kernel
def t131756 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131756_ok : checkTreeNode 12 85 12 [1,6,0,9,0,8,4,10,0,2,3] [11] [] t131756 = true := by
  decide +kernel
def t131755 : CertTree := (.advance 5 7 t167448)
theorem t131755_ok : checkTreeNode 12 85 12 [1,6,0,9,10,8,4,0,11,2,3] [] [] t131755 = true := by
  dsimp only [t131755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167448_ok]
  decide +kernel
def t131754 : CertTree := (.advance 5 7 t167447)
theorem t131754_ok : checkTreeNode 12 85 12 [1,6,0,9,10,8,4,11,0,2,3] [] [] t131754 = true := by
  dsimp only [t131754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167447_ok]
  decide +kernel
def t131753 : CertTree := (.conflictDup 0 3 4 6)
theorem t131753_ok : checkTreeNode 12 85 12 [1,6,11,9,10,8,4,0,0,2,3] [] [] t131753 = true := by
  decide +kernel
def t131752 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131752_ok : checkTreeNode 12 85 12 [1,6,0,9,10,8,4,0,0,2,3] [11] [] t131752 = true := by
  decide +kernel
def t131751 : CertTree := (.conflictDup 1 3 8 11)
theorem t131751_ok : checkTreeNode 12 85 12 [1,6,10,9,0,8,4,0,11,2,3] [] [] t131751 = true := by
  decide +kernel
def t131750 : CertTree := (.advance 5 7 t167446)
theorem t131750_ok : checkTreeNode 12 85 12 [1,6,10,9,0,8,4,11,0,2,3] [] [] t131750 = true := by
  dsimp only [t131750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167446_ok]
  decide +kernel
def t131749 : CertTree := (.conflictDup 2 4 4 6)
theorem t131749_ok : checkTreeNode 12 85 12 [1,6,10,9,11,8,4,0,0,2,3] [] [] t131749 = true := by
  decide +kernel
def t131748 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131748_ok : checkTreeNode 12 85 12 [1,6,10,9,0,8,4,0,0,2,3] [11] [] t131748 = true := by
  decide +kernel
def t131747 : CertTree := (.conflictDup 0 3 8 11)
theorem t131747_ok : checkTreeNode 12 85 12 [1,6,9,0,0,8,4,10,11,2,3] [] [] t131747 = true := by
  decide +kernel
def t131746 : CertTree := (.advance 5 7 t167445)
theorem t131746_ok : checkTreeNode 12 85 12 [1,6,9,0,11,8,4,10,0,2,3] [] [] t131746 = true := by
  dsimp only [t131746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167445_ok]
  decide +kernel
def t131745 : CertTree := (.advance 5 7 t167444)
theorem t131745_ok : checkTreeNode 12 85 12 [1,6,9,11,0,8,4,10,0,2,3] [] [] t131745 = true := by
  dsimp only [t131745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167444_ok]
  decide +kernel
def t131744 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t131744_ok : checkTreeNode 12 85 12 [1,6,9,0,0,8,4,10,0,2,3] [11] [] t131744 = true := by
  decide +kernel
def t131743 : CertTree := (.conflictDup 0 3 8 11)
theorem t131743_ok : checkTreeNode 12 85 12 [1,6,9,0,10,8,4,0,11,2,3] [] [] t131743 = true := by
  decide +kernel
def t131742 : CertTree := (.conflictDup 1 3 6 8)
theorem t131742_ok : checkTreeNode 12 85 12 [1,6,9,0,10,8,4,11,0,2,3] [] [] t131742 = true := by
  decide +kernel
def t131741 : CertTree := (.advance 5 7 t167443)
theorem t131741_ok : checkTreeNode 12 85 12 [1,6,9,11,10,8,4,0,0,2,3] [] [] t131741 = true := by
  dsimp only [t131741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167443_ok]
  decide +kernel
def t131740 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t131740_ok : checkTreeNode 12 85 12 [1,6,9,0,10,8,4,0,0,2,3] [11] [] t131740 = true := by
  decide +kernel
def t131739 : CertTree := (.conflictDup 0 3 8 11)
theorem t131739_ok : checkTreeNode 12 85 12 [1,6,9,10,0,8,4,0,11,2,3] [] [] t131739 = true := by
  decide +kernel
def t131738 : CertTree := (.conflictDup 1 3 6 8)
theorem t131738_ok : checkTreeNode 12 85 12 [1,6,9,10,0,8,4,11,0,2,3] [] [] t131738 = true := by
  decide +kernel
def t131737 : CertTree := (.conflictDup 2 4 4 6)
theorem t131737_ok : checkTreeNode 12 85 12 [1,6,9,10,11,8,4,0,0,2,3] [] [] t131737 = true := by
  decide +kernel
def t131736 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131736_ok : checkTreeNode 12 85 12 [1,6,9,10,0,8,4,0,0,2,3] [11] [] t131736 = true := by
  decide +kernel
def t131735 : CertTree := (.branch false t167439 [(2,t167440),(5,t167441),(7,t167442)])
theorem t131735_ok : checkTreeNode 12 85 12 [1,6,0,10,8,0,4,0,9,2,3] [] [] t131735 = true := by
  dsimp only [t131735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167439_ok,t167440_ok,t167441_ok,t167442_ok]
  decide +kernel
def t131734 : CertTree := (.branch false t167435 [(3,t167436),(5,t167437),(7,t167438)])
theorem t131734_ok : checkTreeNode 12 85 12 [1,6,10,0,8,0,4,0,9,2,3] [] [] t131734 = true := by
  dsimp only [t131734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167435_ok,t167436_ok,t167437_ok,t167438_ok]
  decide +kernel
def t131733 : CertTree := (.conflictDup 6 8 8 10)
theorem t131733_ok : checkTreeNode 12 85 12 [1,6,0,0,8,10,4,9,11,2,3] [] [] t131733 = true := by
  decide +kernel
def t131732 : CertTree := (.branch false t167432 [(2,t167433),(8,t167434)])
theorem t131732_ok : checkTreeNode 12 85 12 [1,6,0,11,8,10,4,9,0,2,3] [] [] t131732 = true := by
  dsimp only [t131732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167432_ok,t167433_ok,t167434_ok]
  decide +kernel
def t131731 : CertTree := (.conflictDup 0 3 4 6)
theorem t131731_ok : checkTreeNode 12 85 12 [1,6,11,0,8,10,4,9,0,2,3] [] [] t131731 = true := by
  decide +kernel
def t131730 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131730_ok : checkTreeNode 12 85 12 [1,6,0,0,8,10,4,9,0,2,3] [11] [] t131730 = true := by
  decide +kernel
def t131729 : CertTree := (.conflictDup 6 8 8 10)
theorem t131729_ok : checkTreeNode 12 85 12 [1,6,0,10,8,0,4,9,11,2,3] [] [] t131729 = true := by
  decide +kernel
def t131728 : CertTree := (.branch false t167429 [(2,t167430),(8,t167431)])
theorem t131728_ok : checkTreeNode 12 85 12 [1,6,0,10,8,11,4,9,0,2,3] [] [] t131728 = true := by
  dsimp only [t131728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167429_ok,t167430_ok,t167431_ok]
  decide +kernel
def t131727 : CertTree := (.conflictDup 0 3 3 5)
theorem t131727_ok : checkTreeNode 12 85 12 [1,6,11,10,8,0,4,9,0,2,3] [] [] t131727 = true := by
  decide +kernel
def t131726 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t131726_ok : checkTreeNode 12 85 12 [1,6,0,10,8,0,4,9,0,2,3] [11] [] t131726 = true := by
  decide +kernel
def t131725 : CertTree := (.conflictDup 1 3 8 11)
theorem t131725_ok : checkTreeNode 12 85 12 [1,6,10,0,8,0,4,9,11,2,3] [] [] t131725 = true := by
  decide +kernel
def t131724 : CertTree := (.branch false t167426 [(3,t167427),(8,t167428)])
theorem t131724_ok : checkTreeNode 12 85 12 [1,6,10,0,8,11,4,9,0,2,3] [] [] t131724 = true := by
  dsimp only [t131724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167426_ok,t167427_ok,t167428_ok]
  decide +kernel
def t131723 : CertTree := (.branch false t167423 [(5,t167424),(8,t167425)])
theorem t131723_ok : checkTreeNode 12 85 12 [1,6,10,11,8,0,4,9,0,2,3] [] [] t131723 = true := by
  dsimp only [t131723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167423_ok,t167424_ok,t167425_ok]
  decide +kernel
def t131722 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t131722_ok : checkTreeNode 12 85 12 [1,6,10,0,8,0,4,9,0,2,3] [11] [] t131722 = true := by
  decide +kernel
def t131721 : CertTree := (.conflictDup 6 8 8 11)
theorem t131721_ok : checkTreeNode 12 85 12 [1,6,0,0,8,9,4,11,10,2,3] [] [] t131721 = true := by
  decide +kernel
def t131720 : CertTree := (.advance 8 10 t167422)
theorem t131720_ok : checkTreeNode 12 85 12 [1,6,0,11,8,9,4,0,10,2,3] [] [] t131720 = true := by
  dsimp only [t131720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167422_ok]
  decide +kernel
def t131719 : CertTree := (.conflictDup 1 3 4 6)
theorem t131719_ok : checkTreeNode 12 85 12 [1,6,11,0,8,9,4,0,10,2,3] [] [] t131719 = true := by
  decide +kernel
def t131718 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t131718_ok : checkTreeNode 12 85 12 [1,6,0,0,8,9,4,0,10,2,3] [11] [] t131718 = true := by
  decide +kernel
def t131717 : CertTree := (.conflictDup 5 7 8 10)
theorem t131717_ok : checkTreeNode 12 85 12 [1,6,0,0,8,9,4,10,11,2,3] [] [] t131717 = true := by
  decide +kernel
def t131716 : CertTree := (.branch false t167419 [(2,t167420),(8,t167421)])
theorem t131716_ok : checkTreeNode 12 85 12 [1,6,0,11,8,9,4,10,0,2,3] [] [] t131716 = true := by
  dsimp only [t131716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167419_ok,t167420_ok,t167421_ok]
  decide +kernel
def t131715 : CertTree := (.conflictDup 1 3 4 6)
theorem t131715_ok : checkTreeNode 12 85 12 [1,6,11,0,8,9,4,10,0,2,3] [] [] t131715 = true := by
  decide +kernel
def t131714 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131714_ok : checkTreeNode 12 85 12 [1,6,0,0,8,9,4,10,0,2,3] [11] [] t131714 = true := by
  decide +kernel
def t131713 : CertTree := (.conflictDup 5 7 8 10)
theorem t131713_ok : checkTreeNode 12 85 12 [1,6,0,10,8,9,4,0,11,2,3] [] [] t131713 = true := by
  decide +kernel
def t131712 : CertTree := (.branch false t167416 [(2,t167417),(8,t167418)])
theorem t131712_ok : checkTreeNode 12 85 12 [1,6,0,10,8,9,4,11,0,2,3] [] [] t131712 = true := by
  dsimp only [t131712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167416_ok,t167417_ok,t167418_ok]
  decide +kernel
def t131711 : CertTree := (.conflictDup 2 4 4 7)
theorem t131711_ok : checkTreeNode 12 85 12 [1,6,11,10,8,9,4,0,0,2,3] [] [] t131711 = true := by
  decide +kernel
def t131710 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131710_ok : checkTreeNode 12 85 12 [1,6,0,10,8,9,4,0,0,2,3] [11] [] t131710 = true := by
  decide +kernel
def t131709 : CertTree := (.conflictDup 6 8 8 11)
theorem t131709_ok : checkTreeNode 12 85 12 [1,6,0,9,8,0,4,11,10,2,3] [] [] t131709 = true := by
  decide +kernel
def t131708 : CertTree := (.conflictDup 5 7 8 11)
theorem t131708_ok : checkTreeNode 12 85 12 [1,6,0,9,8,11,4,0,10,2,3] [] [] t131708 = true := by
  decide +kernel
def t131707 : CertTree := (.conflictDup 1 3 3 5)
theorem t131707_ok : checkTreeNode 12 85 12 [1,6,11,9,8,0,4,0,10,2,3] [] [] t131707 = true := by
  decide +kernel
def t131706 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t131706_ok : checkTreeNode 12 85 12 [1,6,0,9,8,0,4,0,10,2,3] [11] [] t131706 = true := by
  decide +kernel
def t131705 : CertTree := (.branch false t167413 [(2,t167414),(5,t167415)])
theorem t131705_ok : checkTreeNode 12 85 12 [1,6,0,9,8,0,4,10,11,2,3] [] [] t131705 = true := by
  dsimp only [t131705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167413_ok,t167414_ok,t167415_ok]
  decide +kernel
def t131704 : CertTree := (.branch false t167410 [(2,t167411),(8,t167412)])
theorem t131704_ok : checkTreeNode 12 85 12 [1,6,0,9,8,11,4,10,0,2,3] [] [] t131704 = true := by
  dsimp only [t131704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167410_ok,t167411_ok,t167412_ok]
  decide +kernel
def t131703 : CertTree := (.conflictDup 1 3 3 5)
theorem t131703_ok : checkTreeNode 12 85 12 [1,6,11,9,8,0,4,10,0,2,3] [] [] t131703 = true := by
  decide +kernel
def t131702 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t131702_ok : checkTreeNode 12 85 12 [1,6,0,9,8,0,4,10,0,2,3] [11] [] t131702 = true := by
  decide +kernel
def t131701 : CertTree := (.branch false t167407 [(2,t167408),(7,t167409)])
theorem t131701_ok : checkTreeNode 12 85 12 [1,6,0,9,8,10,4,0,11,2,3] [] [] t131701 = true := by
  dsimp only [t131701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167407_ok,t167408_ok,t167409_ok]
  decide +kernel
def t131700 : CertTree := (.branch false t167404 [(2,t167405),(8,t167406)])
theorem t131700_ok : checkTreeNode 12 85 12 [1,6,0,9,8,10,4,11,0,2,3] [] [] t131700 = true := by
  dsimp only [t131700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167404_ok,t167405_ok,t167406_ok]
  decide +kernel
def t131699 : CertTree := (.conflictDup 0 3 4 6)
theorem t131699_ok : checkTreeNode 12 85 12 [1,6,11,9,8,10,4,0,0,2,3] [] [] t131699 = true := by
  decide +kernel
def t131698 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131698_ok : checkTreeNode 12 85 12 [1,6,0,9,8,10,4,0,0,2,3] [11] [] t131698 = true := by
  decide +kernel
def t131697 : CertTree := (.conflictDup 0 3 8 11)
theorem t131697_ok : checkTreeNode 12 85 12 [1,6,9,0,8,0,4,10,11,2,3] [] [] t131697 = true := by
  decide +kernel
def t131696 : CertTree := (.conflictDup 1 3 5 7)
theorem t131696_ok : checkTreeNode 12 85 12 [1,6,9,0,8,11,4,10,0,2,3] [] [] t131696 = true := by
  decide +kernel
def t131695 : CertTree := (.branch false t167401 [(5,t167402),(8,t167403)])
theorem t131695_ok : checkTreeNode 12 85 12 [1,6,9,11,8,0,4,10,0,2,3] [] [] t131695 = true := by
  dsimp only [t131695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167401_ok,t167402_ok,t167403_ok]
  decide +kernel
def t131694 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t131694_ok : checkTreeNode 12 85 12 [1,6,9,0,8,0,4,10,0,2,3] [11] [] t131694 = true := by
  decide +kernel
def t131693 : CertTree := (.conflictDup 0 3 8 11)
theorem t131693_ok : checkTreeNode 12 85 12 [1,6,9,0,8,10,4,0,11,2,3] [] [] t131693 = true := by
  decide +kernel
def t131692 : CertTree := (.conflictDup 1 3 6 8)
theorem t131692_ok : checkTreeNode 12 85 12 [1,6,9,0,8,10,4,11,0,2,3] [] [] t131692 = true := by
  decide +kernel
def t131691 : CertTree := (.branch false t167398 [(7,t167399),(8,t167400)])
theorem t131691_ok : checkTreeNode 12 85 12 [1,6,9,11,8,10,4,0,0,2,3] [] [] t131691 = true := by
  dsimp only [t131691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167398_ok,t167399_ok,t167400_ok]
  decide +kernel
def t131690 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t131690_ok : checkTreeNode 12 85 12 [1,6,9,0,8,10,4,0,0,2,3] [11] [] t131690 = true := by
  decide +kernel
def t131689 : CertTree := (.conflictDup 0 3 8 11)
theorem t131689_ok : checkTreeNode 12 85 12 [1,6,9,10,8,0,4,0,11,2,3] [] [] t131689 = true := by
  decide +kernel
def t131688 : CertTree := (.conflictDup 1 3 6 8)
theorem t131688_ok : checkTreeNode 12 85 12 [1,6,9,10,8,0,4,11,0,2,3] [] [] t131688 = true := by
  decide +kernel
def t131687 : CertTree := (.conflictDup 1 3 5 7)
theorem t131687_ok : checkTreeNode 12 85 12 [1,6,9,10,8,11,4,0,0,2,3] [] [] t131687 = true := by
  decide +kernel
def t131686 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t131686_ok : checkTreeNode 12 85 12 [1,6,9,10,8,0,4,0,0,2,3] [11] [] t131686 = true := by
  decide +kernel
def t93560 : CertTree := (.conflictDup 5 7 8 10)
theorem t93560_ok : checkTreeNode 12 85 11 [1,6,0,0,0,8,4,9,10,2,3] [] [] t93560 = true := by
  decide +kernel
def t93559 : CertTree := (.branch false t131776 [(2,t131777),(3,t131778),(8,t131779)])
theorem t93559_ok : checkTreeNode 12 85 11 [1,6,0,0,10,8,4,9,0,2,3] [] [] t93559 = true := by
  dsimp only [t93559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131776_ok,t131777_ok,t131778_ok,t131779_ok]
  decide +kernel
def t93558 : CertTree := (.branch false t131772 [(2,t131773),(4,t131774),(8,t131775)])
theorem t93558_ok : checkTreeNode 12 85 11 [1,6,0,10,0,8,4,9,0,2,3] [] [] t93558 = true := by
  dsimp only [t93558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131772_ok,t131773_ok,t131774_ok,t131775_ok]
  decide +kernel
def t93557 : CertTree := (.branch false t131768 [(3,t131769),(4,t131770),(8,t131771)])
theorem t93557_ok : checkTreeNode 12 85 11 [1,6,10,0,0,8,4,9,0,2,3] [] [] t93557 = true := by
  dsimp only [t93557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131768_ok,t131769_ok,t131770_ok,t131771_ok]
  decide +kernel
def t93556 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t93556_ok : checkTreeNode 12 85 11 [1,6,0,0,0,8,4,9,0,2,3] [10] [] t93556 = true := by
  decide +kernel
def t93555 : CertTree := (.conflictDup 5 7 8 10)
theorem t93555_ok : checkTreeNode 12 85 11 [1,6,0,0,9,8,4,0,10,2,3] [] [] t93555 = true := by
  decide +kernel
def t93554 : CertTree := (.branch false t131764 [(2,t131765),(3,t131766),(8,t131767)])
theorem t93554_ok : checkTreeNode 12 85 11 [1,6,0,0,9,8,4,10,0,2,3] [] [] t93554 = true := by
  dsimp only [t93554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131764_ok,t131765_ok,t131766_ok,t131767_ok]
  decide +kernel
def t93553 : CertTree := (.branch false t131760 [(2,t131761),(7,t131762),(8,t131763)])
theorem t93553_ok : checkTreeNode 12 85 11 [1,6,0,10,9,8,4,0,0,2,3] [] [] t93553 = true := by
  dsimp only [t93553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131760_ok,t131761_ok,t131762_ok,t131763_ok]
  decide +kernel
def t93552 : CertTree := (.conflictDup 0 3 4 6)
theorem t93552_ok : checkTreeNode 12 85 11 [1,6,10,0,9,8,4,0,0,2,3] [] [] t93552 = true := by
  decide +kernel
def t93551 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t93551_ok : checkTreeNode 12 85 11 [1,6,0,0,9,8,4,0,0,2,3] [10] [] t93551 = true := by
  decide +kernel
def t93550 : CertTree := (.conflictDup 5 7 8 10)
theorem t93550_ok : checkTreeNode 12 85 11 [1,6,0,9,0,8,4,0,10,2,3] [] [] t93550 = true := by
  decide +kernel
def t93549 : CertTree := (.branch false t131756 [(2,t131757),(4,t131758),(8,t131759)])
theorem t93549_ok : checkTreeNode 12 85 11 [1,6,0,9,0,8,4,10,0,2,3] [] [] t93549 = true := by
  dsimp only [t93549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131756_ok,t131757_ok,t131758_ok,t131759_ok]
  decide +kernel
def t93548 : CertTree := (.branch false t131752 [(2,t131753),(7,t131754),(8,t131755)])
theorem t93548_ok : checkTreeNode 12 85 11 [1,6,0,9,10,8,4,0,0,2,3] [] [] t93548 = true := by
  dsimp only [t93548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131752_ok,t131753_ok,t131754_ok,t131755_ok]
  decide +kernel
def t93547 : CertTree := (.branch false t131748 [(4,t131749),(7,t131750),(8,t131751)])
theorem t93547_ok : checkTreeNode 12 85 11 [1,6,10,9,0,8,4,0,0,2,3] [] [] t93547 = true := by
  dsimp only [t93547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131748_ok,t131749_ok,t131750_ok,t131751_ok]
  decide +kernel
def t93546 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t93546_ok : checkTreeNode 12 85 11 [1,6,0,9,0,8,4,0,0,2,3] [10] [] t93546 = true := by
  decide +kernel
def t93545 : CertTree := (.conflictDup 1 3 8 11)
theorem t93545_ok : checkTreeNode 12 85 11 [1,6,9,0,0,8,4,0,10,2,3] [] [] t93545 = true := by
  decide +kernel
def t93544 : CertTree := (.branch false t131744 [(3,t131745),(4,t131746),(8,t131747)])
theorem t93544_ok : checkTreeNode 12 85 11 [1,6,9,0,0,8,4,10,0,2,3] [] [] t93544 = true := by
  dsimp only [t93544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131744_ok,t131745_ok,t131746_ok,t131747_ok]
  decide +kernel
def t93543 : CertTree := (.branch false t131740 [(3,t131741),(7,t131742),(8,t131743)])
theorem t93543_ok : checkTreeNode 12 85 11 [1,6,9,0,10,8,4,0,0,2,3] [] [] t93543 = true := by
  dsimp only [t93543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131740_ok,t131741_ok,t131742_ok,t131743_ok]
  decide +kernel
def t93542 : CertTree := (.branch false t131736 [(4,t131737),(7,t131738),(8,t131739)])
theorem t93542_ok : checkTreeNode 12 85 11 [1,6,9,10,0,8,4,0,0,2,3] [] [] t93542 = true := by
  dsimp only [t93542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131736_ok,t131737_ok,t131738_ok,t131739_ok]
  decide +kernel
def t93541 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t93541_ok : checkTreeNode 12 85 11 [1,6,9,0,0,8,4,0,0,2,3] [10] [] t93541 = true := by
  decide +kernel
def t93540 : CertTree := (.conflictDup 6 8 8 11)
theorem t93540_ok : checkTreeNode 12 85 11 [1,6,0,0,8,0,4,10,9,2,3] [] [] t93540 = true := by
  decide +kernel
def t93539 : CertTree := (.conflictDup 5 7 8 11)
theorem t93539_ok : checkTreeNode 12 85 11 [1,6,0,0,8,10,4,0,9,2,3] [] [] t93539 = true := by
  decide +kernel
def t93538 : CertTree := (.advance 8 10 t131735)
theorem t93538_ok : checkTreeNode 12 85 11 [1,6,0,10,8,0,4,0,9,2,3] [] [] t93538 = true := by
  dsimp only [t93538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131735_ok]
  decide +kernel
def t93537 : CertTree := (.advance 8 10 t131734)
theorem t93537_ok : checkTreeNode 12 85 11 [1,6,10,0,8,0,4,0,9,2,3] [] [] t93537 = true := by
  dsimp only [t93537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131734_ok]
  decide +kernel
def t93536 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t93536_ok : checkTreeNode 12 85 11 [1,6,0,0,8,0,4,0,9,2,3] [10] [] t93536 = true := by
  decide +kernel
def t93535 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t93535_ok : checkTreeNode 12 85 11 [1,6,0,0,8,0,4,9,10,2,3] [] [] t93535 = true := by
  decide +kernel
def t93534 : CertTree := (.branch false t131730 [(2,t131731),(3,t131732),(8,t131733)])
theorem t93534_ok : checkTreeNode 12 85 11 [1,6,0,0,8,10,4,9,0,2,3] [] [] t93534 = true := by
  dsimp only [t93534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131730_ok,t131731_ok,t131732_ok,t131733_ok]
  decide +kernel
def t93533 : CertTree := (.branch false t131726 [(2,t131727),(5,t131728),(8,t131729)])
theorem t93533_ok : checkTreeNode 12 85 11 [1,6,0,10,8,0,4,9,0,2,3] [] [] t93533 = true := by
  dsimp only [t93533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131726_ok,t131727_ok,t131728_ok,t131729_ok]
  decide +kernel
def t93532 : CertTree := (.branch false t131722 [(3,t131723),(5,t131724),(8,t131725)])
theorem t93532_ok : checkTreeNode 12 85 11 [1,6,10,0,8,0,4,9,0,2,3] [] [] t93532 = true := by
  dsimp only [t93532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131722_ok,t131723_ok,t131724_ok,t131725_ok]
  decide +kernel
def t93531 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93531_ok : checkTreeNode 12 85 11 [1,6,0,0,8,0,4,9,0,2,3] [10] [] t93531 = true := by
  decide +kernel
def t93530 : CertTree := (.branch false t131718 [(2,t131719),(3,t131720),(7,t131721)])
theorem t93530_ok : checkTreeNode 12 85 11 [1,6,0,0,8,9,4,0,10,2,3] [] [] t93530 = true := by
  dsimp only [t93530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131718_ok,t131719_ok,t131720_ok,t131721_ok]
  decide +kernel
def t93529 : CertTree := (.branch false t131714 [(2,t131715),(3,t131716),(8,t131717)])
theorem t93529_ok : checkTreeNode 12 85 11 [1,6,0,0,8,9,4,10,0,2,3] [] [] t93529 = true := by
  dsimp only [t93529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131714_ok,t131715_ok,t131716_ok,t131717_ok]
  decide +kernel
def t93528 : CertTree := (.branch false t131710 [(2,t131711),(7,t131712),(8,t131713)])
theorem t93528_ok : checkTreeNode 12 85 11 [1,6,0,10,8,9,4,0,0,2,3] [] [] t93528 = true := by
  dsimp only [t93528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131710_ok,t131711_ok,t131712_ok,t131713_ok]
  decide +kernel
def t93527 : CertTree := (.conflictDup 0 3 4 6)
theorem t93527_ok : checkTreeNode 12 85 11 [1,6,10,0,8,9,4,0,0,2,3] [] [] t93527 = true := by
  decide +kernel
def t93526 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t93526_ok : checkTreeNode 12 85 11 [1,6,0,0,8,9,4,0,0,2,3] [10] [] t93526 = true := by
  decide +kernel
def t93525 : CertTree := (.branch false t131706 [(2,t131707),(5,t131708),(7,t131709)])
theorem t93525_ok : checkTreeNode 12 85 11 [1,6,0,9,8,0,4,0,10,2,3] [] [] t93525 = true := by
  dsimp only [t93525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131706_ok,t131707_ok,t131708_ok,t131709_ok]
  decide +kernel
def t93524 : CertTree := (.branch false t131702 [(2,t131703),(5,t131704),(8,t131705)])
theorem t93524_ok : checkTreeNode 12 85 11 [1,6,0,9,8,0,4,10,0,2,3] [] [] t93524 = true := by
  dsimp only [t93524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131702_ok,t131703_ok,t131704_ok,t131705_ok]
  decide +kernel
def t93523 : CertTree := (.branch false t131698 [(2,t131699),(7,t131700),(8,t131701)])
theorem t93523_ok : checkTreeNode 12 85 11 [1,6,0,9,8,10,4,0,0,2,3] [] [] t93523 = true := by
  dsimp only [t93523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131698_ok,t131699_ok,t131700_ok,t131701_ok]
  decide +kernel
def t93522 : CertTree := (.conflictDup 0 3 3 5)
theorem t93522_ok : checkTreeNode 12 85 11 [1,6,10,9,8,0,4,0,0,2,3] [] [] t93522 = true := by
  decide +kernel
def t93521 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t93521_ok : checkTreeNode 12 85 11 [1,6,0,9,8,0,4,0,0,2,3] [10] [] t93521 = true := by
  decide +kernel
def t93520 : CertTree := (.conflictDup 1 3 8 11)
theorem t93520_ok : checkTreeNode 12 85 11 [1,6,9,0,8,0,4,0,10,2,3] [] [] t93520 = true := by
  decide +kernel
def t93519 : CertTree := (.branch false t131694 [(3,t131695),(5,t131696),(8,t131697)])
theorem t93519_ok : checkTreeNode 12 85 11 [1,6,9,0,8,0,4,10,0,2,3] [] [] t93519 = true := by
  dsimp only [t93519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131694_ok,t131695_ok,t131696_ok,t131697_ok]
  decide +kernel
def t93518 : CertTree := (.branch false t131690 [(3,t131691),(7,t131692),(8,t131693)])
theorem t93518_ok : checkTreeNode 12 85 11 [1,6,9,0,8,10,4,0,0,2,3] [] [] t93518 = true := by
  dsimp only [t93518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131690_ok,t131691_ok,t131692_ok,t131693_ok]
  decide +kernel
def t93517 : CertTree := (.branch false t131686 [(5,t131687),(7,t131688),(8,t131689)])
theorem t93517_ok : checkTreeNode 12 85 11 [1,6,9,10,8,0,4,0,0,2,3] [] [] t93517 = true := by
  dsimp only [t93517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131686_ok,t131687_ok,t131688_ok,t131689_ok]
  decide +kernel
def t93516 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t93516_ok : checkTreeNode 12 85 11 [1,6,9,0,8,0,4,0,0,2,3] [10] [] t93516 = true := by
  decide +kernel
def t56841 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t56841_ok : checkTreeNode 12 85 10 [1,6,0,0,0,8,4,0,9,2,3] [] [] t56841 = true := by
  decide +kernel
def t56840 : CertTree := (.branch false t93556 [(2,t93557),(3,t93558),(4,t93559),(8,t93560)])
theorem t56840_ok : checkTreeNode 12 85 10 [1,6,0,0,0,8,4,9,0,2,3] [] [] t56840 = true := by
  dsimp only [t56840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93556_ok,t93557_ok,t93558_ok,t93559_ok,t93560_ok]
  decide +kernel
def t56839 : CertTree := (.branch false t93551 [(2,t93552),(3,t93553),(7,t93554),(8,t93555)])
theorem t56839_ok : checkTreeNode 12 85 10 [1,6,0,0,9,8,4,0,0,2,3] [] [] t56839 = true := by
  dsimp only [t56839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93551_ok,t93552_ok,t93553_ok,t93554_ok,t93555_ok]
  decide +kernel
def t56838 : CertTree := (.branch false t93546 [(2,t93547),(4,t93548),(7,t93549),(8,t93550)])
theorem t56838_ok : checkTreeNode 12 85 10 [1,6,0,9,0,8,4,0,0,2,3] [] [] t56838 = true := by
  dsimp only [t56838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93546_ok,t93547_ok,t93548_ok,t93549_ok,t93550_ok]
  decide +kernel
def t56837 : CertTree := (.branch false t93541 [(3,t93542),(4,t93543),(7,t93544),(8,t93545)])
theorem t56837_ok : checkTreeNode 12 85 10 [1,6,9,0,0,8,4,0,0,2,3] [] [] t56837 = true := by
  dsimp only [t56837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93541_ok,t93542_ok,t93543_ok,t93544_ok,t93545_ok]
  decide +kernel
def t56836 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t56836_ok : checkTreeNode 12 85 10 [1,6,0,0,0,8,4,0,0,2,3] [9] [] t56836 = true := by
  decide +kernel
def t56835 : CertTree := (.branch false t93536 [(2,t93537),(3,t93538),(5,t93539),(7,t93540)])
theorem t56835_ok : checkTreeNode 12 85 10 [1,6,0,0,8,0,4,0,9,2,3] [] [] t56835 = true := by
  dsimp only [t56835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93536_ok,t93537_ok,t93538_ok,t93539_ok,t93540_ok]
  decide +kernel
def t56834 : CertTree := (.branch false t93531 [(2,t93532),(3,t93533),(5,t93534),(8,t93535)])
theorem t56834_ok : checkTreeNode 12 85 10 [1,6,0,0,8,0,4,9,0,2,3] [] [] t56834 = true := by
  dsimp only [t56834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93531_ok,t93532_ok,t93533_ok,t93534_ok,t93535_ok]
  decide +kernel
def t56833 : CertTree := (.branch false t93526 [(2,t93527),(3,t93528),(7,t93529),(8,t93530)])
theorem t56833_ok : checkTreeNode 12 85 10 [1,6,0,0,8,9,4,0,0,2,3] [] [] t56833 = true := by
  dsimp only [t56833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93526_ok,t93527_ok,t93528_ok,t93529_ok,t93530_ok]
  decide +kernel
def t56832 : CertTree := (.branch false t93521 [(2,t93522),(5,t93523),(7,t93524),(8,t93525)])
theorem t56832_ok : checkTreeNode 12 85 10 [1,6,0,9,8,0,4,0,0,2,3] [] [] t56832 = true := by
  dsimp only [t56832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93521_ok,t93522_ok,t93523_ok,t93524_ok,t93525_ok]
  decide +kernel
def t56831 : CertTree := (.branch false t93516 [(3,t93517),(5,t93518),(7,t93519),(8,t93520)])
theorem t56831_ok : checkTreeNode 12 85 10 [1,6,9,0,8,0,4,0,0,2,3] [] [] t56831 = true := by
  dsimp only [t56831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93516_ok,t93517_ok,t93518_ok,t93519_ok,t93520_ok]
  decide +kernel
def t56830 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t56830_ok : checkTreeNode 12 85 10 [1,6,0,0,8,0,4,0,0,2,3] [9] [] t56830 = true := by
  decide +kernel
def t30376 : CertTree := (.branch false t56836 [(2,t56837),(3,t56838),(4,t56839),(7,t56840),(8,t56841)])
theorem t30376_ok : checkTreeNode 12 85 9 [1,6,0,0,0,8,4,0,0,2,3] [] [] t30376 = true := by
  dsimp only [t30376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56836_ok,t56837_ok,t56838_ok,t56839_ok,t56840_ok,t56841_ok]
  decide +kernel
def t30375 : CertTree := (.branch false t56830 [(2,t56831),(3,t56832),(5,t56833),(7,t56834),(8,t56835)])
theorem t30375_ok : checkTreeNode 12 85 9 [1,6,0,0,8,0,4,0,0,2,3] [] [] t30375 = true := by
  dsimp only [t30375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56830_ok,t56831_ok,t56832_ok,t56833_ok,t56834_ok,t56835_ok]
  decide +kernel
end Pure12L85
