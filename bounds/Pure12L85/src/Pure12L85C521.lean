import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210308 : CertTree := (.conflictDup 0 4 8 11)
theorem t210308_ok : checkTreeNode 12 85 17 [1,4,10,13,7,11,6,2,16,9,3] [] [] t210308 = true := by
  decide +kernel
def t210307 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210307_ok : checkTreeNode 12 85 17 [1,4,10,13,7,11,6,2,0,9,3] [16] [] t210307 = true := by
  decide +kernel
def t208627 : CertTree := (.branch false t210307 [(8,t210308)])
theorem t208627_ok : checkTreeNode 12 85 16 [1,4,10,13,7,11,6,2,0,9,3] [] [] t208627 = true := by
  dsimp only [t208627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210307_ok,t210308_ok]
  decide +kernel
def t202899 : CertTree := (.advance 0 3 t208627)
theorem t202899_ok : checkTreeNode 12 85 15 [1,4,10,13,7,11,6,2,0,9,3] [] [] t202899 = true := by
  dsimp only [t202899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208627_ok]
  decide +kernel
def t189719 : CertTree := (.conflictDup 4 6 8 10)
theorem t189719_ok : checkTreeNode 12 85 14 [1,4,0,12,9,11,6,2,13,7,3] [] [] t189719 = true := by
  decide +kernel
def t189718 : CertTree := (.conflictDup 1 3 5 7)
theorem t189718_ok : checkTreeNode 12 85 14 [1,4,13,12,9,11,6,2,0,7,3] [] [] t189718 = true := by
  decide +kernel
def t189717 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189717_ok : checkTreeNode 12 85 14 [1,4,0,12,9,11,6,2,0,7,3] [13] [] t189717 = true := by
  decide +kernel
def t189716 : CertTree := (.conflictDup 2 4 8 11)
theorem t189716_ok : checkTreeNode 12 85 14 [1,4,12,11,9,0,6,2,13,7,3] [] [] t189716 = true := by
  decide +kernel
def t189715 : CertTree := (.conflictDup 0 4 4 7)
theorem t189715_ok : checkTreeNode 12 85 14 [1,4,12,11,9,13,6,2,0,7,3] [] [] t189715 = true := by
  decide +kernel
def t189714 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189714_ok : checkTreeNode 12 85 14 [1,4,12,11,9,0,6,2,0,7,3] [13] [] t189714 = true := by
  decide +kernel
def t189713 : CertTree := (.conflictDup 5 8 8 10)
theorem t189713_ok : checkTreeNode 12 85 14 [1,4,11,0,9,12,6,2,13,7,3] [] [] t189713 = true := by
  decide +kernel
def t189712 : CertTree := (.conflictDup 0 4 4 8)
theorem t189712_ok : checkTreeNode 12 85 14 [1,4,11,13,9,12,6,2,0,7,3] [] [] t189712 = true := by
  decide +kernel
def t189711 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189711_ok : checkTreeNode 12 85 14 [1,4,11,0,9,12,6,2,0,7,3] [13] [] t189711 = true := by
  decide +kernel
def t189710 : CertTree := (.conflictDup 2 4 8 11)
theorem t189710_ok : checkTreeNode 12 85 14 [1,4,11,12,9,0,6,2,13,7,3] [] [] t189710 = true := by
  decide +kernel
def t189709 : CertTree := (.conflictDup 3 5 5 8)
theorem t189709_ok : checkTreeNode 12 85 14 [1,4,11,12,9,13,6,2,0,7,3] [] [] t189709 = true := by
  decide +kernel
def t189708 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189708_ok : checkTreeNode 12 85 14 [1,4,11,12,9,0,6,2,0,7,3] [13] [] t189708 = true := by
  decide +kernel
def t189707 : CertTree := (.conflictDup 4 6 8 11)
theorem t189707_ok : checkTreeNode 12 85 14 [1,4,0,9,12,11,6,2,13,7,3] [] [] t189707 = true := by
  decide +kernel
def t189706 : CertTree := (.conflictDup 1 3 5 7)
theorem t189706_ok : checkTreeNode 12 85 14 [1,4,13,9,12,11,6,2,0,7,3] [] [] t189706 = true := by
  decide +kernel
def t189705 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189705_ok : checkTreeNode 12 85 14 [1,4,0,9,12,11,6,2,0,7,3] [13] [] t189705 = true := by
  decide +kernel
def t189704 : CertTree := (.conflictDup 3 5 8 10)
theorem t189704_ok : checkTreeNode 12 85 14 [1,4,12,9,11,0,6,2,13,7,3] [] [] t189704 = true := by
  decide +kernel
def t189703 : CertTree := (.conflictDup 2 4 5 8)
theorem t189703_ok : checkTreeNode 12 85 14 [1,4,12,9,11,13,6,2,0,7,3] [] [] t189703 = true := by
  decide +kernel
def t189702 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189702_ok : checkTreeNode 12 85 14 [1,4,12,9,11,0,6,2,0,7,3] [13] [] t189702 = true := by
  decide +kernel
def t189701 : CertTree := (.conflictDup 2 4 8 10)
theorem t189701_ok : checkTreeNode 12 85 14 [1,4,11,9,12,0,6,2,13,7,3] [] [] t189701 = true := by
  decide +kernel
def t189700 : CertTree := (.conflictDup 3 5 5 8)
theorem t189700_ok : checkTreeNode 12 85 14 [1,4,11,9,12,13,6,2,0,7,3] [] [] t189700 = true := by
  decide +kernel
def t189699 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189699_ok : checkTreeNode 12 85 14 [1,4,11,9,12,0,6,2,0,7,3] [13] [] t189699 = true := by
  decide +kernel
def t189698 : CertTree := (.conflictDup 4 7 7 10)
theorem t189698_ok : checkTreeNode 12 85 14 [1,4,10,0,7,11,6,2,13,9,3] [] [] t189698 = true := by
  decide +kernel
def t189697 : CertTree := (.advance 1 3 t202899)
theorem t189697_ok : checkTreeNode 12 85 14 [1,4,10,13,7,11,6,2,0,9,3] [] [] t189697 = true := by
  dsimp only [t189697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202899_ok]
  decide +kernel
def t189696 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189696_ok : checkTreeNode 12 85 14 [1,4,10,0,7,11,6,2,0,9,3] [13] [] t189696 = true := by
  decide +kernel
def t163512 : CertTree := (.conflictDup 5 8 8 10)
theorem t163512_ok : checkTreeNode 12 85 13 [1,4,0,0,9,11,6,2,12,7,3] [] [] t163512 = true := by
  decide +kernel
def t163511 : CertTree := (.branch false t189717 [(2,t189718),(8,t189719)])
theorem t163511_ok : checkTreeNode 12 85 13 [1,4,0,12,9,11,6,2,0,7,3] [] [] t163511 = true := by
  dsimp only [t163511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189717_ok,t189718_ok,t189719_ok]
  decide +kernel
def t163510 : CertTree := (.conflictDup 0 3 5 7)
theorem t163510_ok : checkTreeNode 12 85 13 [1,4,12,0,9,11,6,2,0,7,3] [] [] t163510 = true := by
  decide +kernel
def t163509 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163509_ok : checkTreeNode 12 85 13 [1,4,0,0,9,11,6,2,0,7,3] [12] [] t163509 = true := by
  decide +kernel
def t163508 : CertTree := (.conflictDup 3 5 6 9)
theorem t163508_ok : checkTreeNode 12 85 13 [1,4,0,11,9,0,6,2,12,7,3] [] [] t163508 = true := by
  decide +kernel
def t163507 : CertTree := (.conflictDup 3 5 5 8)
theorem t163507_ok : checkTreeNode 12 85 13 [1,4,0,11,9,12,6,2,0,7,3] [] [] t163507 = true := by
  decide +kernel
def t163506 : CertTree := (.branch false t189714 [(5,t189715),(8,t189716)])
theorem t163506_ok : checkTreeNode 12 85 13 [1,4,12,11,9,0,6,2,0,7,3] [] [] t163506 = true := by
  dsimp only [t163506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189714_ok,t189715_ok,t189716_ok]
  decide +kernel
def t163505 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t163505_ok : checkTreeNode 12 85 13 [1,4,0,11,9,0,6,2,0,7,3] [12] [] t163505 = true := by
  decide +kernel
def t163504 : CertTree := (.dual 13 [(1,p 0x44831468a41852082902),(1,p 0x1120c5162906)] [])
theorem t163504_ok : checkTreeNode 12 85 13 [1,4,11,0,9,0,6,2,12,7,3] [] [] t163504 = true := by
  decide +kernel
def t163503 : CertTree := (.branch false t189711 [(3,t189712),(8,t189713)])
theorem t163503_ok : checkTreeNode 12 85 13 [1,4,11,0,9,12,6,2,0,7,3] [] [] t163503 = true := by
  dsimp only [t163503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189711_ok,t189712_ok,t189713_ok]
  decide +kernel
def t163502 : CertTree := (.branch false t189708 [(5,t189709),(8,t189710)])
theorem t163502_ok : checkTreeNode 12 85 13 [1,4,11,12,9,0,6,2,0,7,3] [] [] t163502 = true := by
  dsimp only [t163502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189708_ok,t189709_ok,t189710_ok]
  decide +kernel
def t163501 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163501_ok : checkTreeNode 12 85 13 [1,4,11,0,9,0,6,2,0,7,3] [12] [] t163501 = true := by
  decide +kernel
def t163500 : CertTree := (.conflictDup 5 8 8 10)
theorem t163500_ok : checkTreeNode 12 85 13 [1,4,0,9,0,11,6,2,12,7,3] [] [] t163500 = true := by
  decide +kernel
def t163499 : CertTree := (.branch false t189705 [(2,t189706),(8,t189707)])
theorem t163499_ok : checkTreeNode 12 85 13 [1,4,0,9,12,11,6,2,0,7,3] [] [] t163499 = true := by
  dsimp only [t163499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189705_ok,t189706_ok,t189707_ok]
  decide +kernel
def t163498 : CertTree := (.conflictDup 0 3 5 7)
theorem t163498_ok : checkTreeNode 12 85 13 [1,4,12,9,0,11,6,2,0,7,3] [] [] t163498 = true := by
  decide +kernel
def t163497 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163497_ok : checkTreeNode 12 85 13 [1,4,0,9,0,11,6,2,0,7,3] [12] [] t163497 = true := by
  decide +kernel
def t163496 : CertTree := (.conflictDup 3 5 6 9)
theorem t163496_ok : checkTreeNode 12 85 13 [1,4,0,9,11,0,6,2,12,7,3] [] [] t163496 = true := by
  decide +kernel
def t163495 : CertTree := (.conflictDup 3 5 5 8)
theorem t163495_ok : checkTreeNode 12 85 13 [1,4,0,9,11,12,6,2,0,7,3] [] [] t163495 = true := by
  decide +kernel
def t163494 : CertTree := (.branch false t189702 [(5,t189703),(8,t189704)])
theorem t163494_ok : checkTreeNode 12 85 13 [1,4,12,9,11,0,6,2,0,7,3] [] [] t163494 = true := by
  dsimp only [t163494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189702_ok,t189703_ok,t189704_ok]
  decide +kernel
def t163493 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t163493_ok : checkTreeNode 12 85 13 [1,4,0,9,11,0,6,2,0,7,3] [12] [] t163493 = true := by
  decide +kernel
def t163492 : CertTree := (.conflictDup 1 4 7 11)
theorem t163492_ok : checkTreeNode 12 85 13 [1,4,11,9,0,0,6,2,12,7,3] [] [] t163492 = true := by
  decide +kernel
def t163491 : CertTree := (.conflictDup 2 4 5 8)
theorem t163491_ok : checkTreeNode 12 85 13 [1,4,11,9,0,12,6,2,0,7,3] [] [] t163491 = true := by
  decide +kernel
def t163490 : CertTree := (.branch false t189699 [(5,t189700),(8,t189701)])
theorem t163490_ok : checkTreeNode 12 85 13 [1,4,11,9,12,0,6,2,0,7,3] [] [] t163490 = true := by
  dsimp only [t163490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189699_ok,t189700_ok,t189701_ok]
  decide +kernel
def t163489 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t163489_ok : checkTreeNode 12 85 13 [1,4,11,9,0,0,6,2,0,7,3] [12] [] t163489 = true := by
  decide +kernel
def t163488 : CertTree := (.branch false t189696 [(3,t189697),(8,t189698)])
theorem t163488_ok : checkTreeNode 12 85 13 [1,4,10,0,7,11,6,2,0,9,3] [] [] t163488 = true := by
  dsimp only [t163488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189696_ok,t189697_ok,t189698_ok]
  decide +kernel
def t125836 : CertTree := (.conflictDup 3 5 8 10)
theorem t125836_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,0,2,6,11,3] [] [] t125836 = true := by
  decide +kernel
def t125835 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t125835_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,11,2,6,0,3] [] [] t125835 = true := by
  decide +kernel
def t125834 : CertTree := (.conflictDup 0 3 4 6)
theorem t125834_ok : checkTreeNode 12 85 12 [1,4,11,10,7,9,0,2,6,0,3] [] [] t125834 = true := by
  decide +kernel
def t125833 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t125833_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,0,2,6,0,3] [11] [] t125833 = true := by
  decide +kernel
def t125832 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t125832_ok : checkTreeNode 12 85 12 [1,4,0,0,9,0,6,2,11,7,3] [] [] t125832 = true := by
  decide +kernel
def t125831 : CertTree := (.branch false t163509 [(2,t163510),(3,t163511),(8,t163512)])
theorem t125831_ok : checkTreeNode 12 85 12 [1,4,0,0,9,11,6,2,0,7,3] [] [] t125831 = true := by
  dsimp only [t125831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163509_ok,t163510_ok,t163511_ok,t163512_ok]
  decide +kernel
def t125830 : CertTree := (.branch false t163505 [(2,t163506),(5,t163507),(8,t163508)])
theorem t125830_ok : checkTreeNode 12 85 12 [1,4,0,11,9,0,6,2,0,7,3] [] [] t125830 = true := by
  dsimp only [t125830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163505_ok,t163506_ok,t163507_ok,t163508_ok]
  decide +kernel
def t125829 : CertTree := (.branch false t163501 [(3,t163502),(5,t163503),(8,t163504)])
theorem t125829_ok : checkTreeNode 12 85 12 [1,4,11,0,9,0,6,2,0,7,3] [] [] t125829 = true := by
  dsimp only [t125829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163501_ok,t163502_ok,t163503_ok,t163504_ok]
  decide +kernel
def t125828 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t125828_ok : checkTreeNode 12 85 12 [1,4,0,0,9,0,6,2,0,7,3] [11] [] t125828 = true := by
  decide +kernel
def t125827 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t125827_ok : checkTreeNode 12 85 12 [1,4,0,9,0,0,6,2,11,7,3] [] [] t125827 = true := by
  decide +kernel
def t125826 : CertTree := (.branch false t163497 [(2,t163498),(4,t163499),(8,t163500)])
theorem t125826_ok : checkTreeNode 12 85 12 [1,4,0,9,0,11,6,2,0,7,3] [] [] t125826 = true := by
  dsimp only [t125826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163497_ok,t163498_ok,t163499_ok,t163500_ok]
  decide +kernel
def t125825 : CertTree := (.branch false t163493 [(2,t163494),(5,t163495),(8,t163496)])
theorem t125825_ok : checkTreeNode 12 85 12 [1,4,0,9,11,0,6,2,0,7,3] [] [] t125825 = true := by
  dsimp only [t125825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163493_ok,t163494_ok,t163495_ok,t163496_ok]
  decide +kernel
def t125824 : CertTree := (.branch false t163489 [(4,t163490),(5,t163491),(8,t163492)])
theorem t125824_ok : checkTreeNode 12 85 12 [1,4,11,9,0,0,6,2,0,7,3] [] [] t125824 = true := by
  dsimp only [t125824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163489_ok,t163490_ok,t163491_ok,t163492_ok]
  decide +kernel
def t125823 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t125823_ok : checkTreeNode 12 85 12 [1,4,0,9,0,0,6,2,0,7,3] [11] [] t125823 = true := by
  decide +kernel
def t125822 : CertTree := (.conflictDup 4 7 8 11)
theorem t125822_ok : checkTreeNode 12 85 12 [1,4,0,0,7,10,6,2,11,9,3] [] [] t125822 = true := by
  decide +kernel
def t125821 : CertTree := (.conflictDup 3 5 5 8)
theorem t125821_ok : checkTreeNode 12 85 12 [1,4,0,11,7,10,6,2,0,9,3] [] [] t125821 = true := by
  decide +kernel
def t125820 : CertTree := (.conflictDup 0 3 5 7)
theorem t125820_ok : checkTreeNode 12 85 12 [1,4,11,0,7,10,6,2,0,9,3] [] [] t125820 = true := by
  decide +kernel
def t125819 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t125819_ok : checkTreeNode 12 85 12 [1,4,0,0,7,10,6,2,0,9,3] [11] [] t125819 = true := by
  decide +kernel
def t125818 : CertTree := (.dual 6 [(1,p 0x44831458a41842082102)] [])
theorem t125818_ok : checkTreeNode 12 85 12 [1,4,10,0,7,0,6,2,11,9,3] [] [] t125818 = true := by
  decide +kernel
def t125817 : CertTree := (.advance 9 11 t163488)
theorem t125817_ok : checkTreeNode 12 85 12 [1,4,10,0,7,11,6,2,0,9,3] [] [] t125817 = true := by
  dsimp only [t125817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163488_ok]
  decide +kernel
def t125816 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t125816_ok : checkTreeNode 12 85 12 [1,4,10,11,7,0,6,2,0,9,3] [] [] t125816 = true := by
  decide +kernel
def t125815 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t125815_ok : checkTreeNode 12 85 12 [1,4,10,0,7,0,6,2,0,9,3] [11] [] t125815 = true := by
  decide +kernel
def t125814 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t125814_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,6,2,11,9,3] [] [] t125814 = true := by
  decide +kernel
def t125813 : CertTree := (.conflictDup 3 5 5 8)
theorem t125813_ok : checkTreeNode 12 85 12 [1,4,0,7,11,10,6,2,0,9,3] [] [] t125813 = true := by
  decide +kernel
def t125812 : CertTree := (.conflictDup 2 4 5 8)
theorem t125812_ok : checkTreeNode 12 85 12 [1,4,11,7,0,10,6,2,0,9,3] [] [] t125812 = true := by
  decide +kernel
def t125811 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125811_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,6,2,0,9,3] [11] [] t125811 = true := by
  decide +kernel
def t88890 : CertTree := (.conflictDup 4 6 8 10)
theorem t88890_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,0,2,6,10,3] [] [] t88890 = true := by
  decide +kernel
def t88889 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t88889_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,10,2,6,0,3] [] [] t88889 = true := by
  decide +kernel
def t88888 : CertTree := (.branch false t125833 [(2,t125834),(6,t125835),(9,t125836)])
theorem t88888_ok : checkTreeNode 12 85 11 [1,4,0,10,7,9,0,2,6,0,3] [] [] t88888 = true := by
  dsimp only [t88888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125833_ok,t125834_ok,t125835_ok,t125836_ok]
  decide +kernel
def t88887 : CertTree := (.dual 10002 [(233,p 0xb96a48b520a92730839468a41852082902),(930,p 0xb96a48b520990730739468a41842082102),(465,p 0x172d4916a41320e6162106)] [])
theorem t88887_ok : checkTreeNode 12 85 11 [1,4,10,0,7,9,0,2,6,0,3] [] [] t88887 = true := by
  decide +kernel
def t88886 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t88886_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,0,2,6,0,3] [10] [] t88886 = true := by
  decide +kernel
def t88885 : CertTree := (.branch false t125828 [(2,t125829),(3,t125830),(5,t125831),(8,t125832)])
theorem t88885_ok : checkTreeNode 12 85 11 [1,4,0,0,9,0,6,2,0,7,3] [] [] t88885 = true := by
  dsimp only [t88885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125828_ok,t125829_ok,t125830_ok,t125831_ok,t125832_ok]
  decide +kernel
def t88884 : CertTree := (.branch false t125823 [(2,t125824),(4,t125825),(5,t125826),(8,t125827)])
theorem t88884_ok : checkTreeNode 12 85 11 [1,4,0,9,0,0,6,2,0,7,3] [] [] t88884 = true := by
  dsimp only [t88884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125823_ok,t125824_ok,t125825_ok,t125826_ok,t125827_ok]
  decide +kernel
def t88883 : CertTree := (.conflictDup 7 9 9 11)
theorem t88883_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,6,2,10,9,3] [] [] t88883 = true := by
  decide +kernel
def t88882 : CertTree := (.branch false t125819 [(2,t125820),(3,t125821),(8,t125822)])
theorem t88882_ok : checkTreeNode 12 85 11 [1,4,0,0,7,10,6,2,0,9,3] [] [] t88882 = true := by
  dsimp only [t88882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125819_ok,t125820_ok,t125821_ok,t125822_ok]
  decide +kernel
def t88881 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t88881_ok : checkTreeNode 12 85 11 [1,4,0,10,7,0,6,2,0,9,3] [] [] t88881 = true := by
  decide +kernel
def t88880 : CertTree := (.branch false t125815 [(3,t125816),(5,t125817),(8,t125818)])
theorem t88880_ok : checkTreeNode 12 85 11 [1,4,10,0,7,0,6,2,0,9,3] [] [] t88880 = true := by
  dsimp only [t88880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125815_ok,t125816_ok,t125817_ok,t125818_ok]
  decide +kernel
def t88879 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t88879_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,6,2,0,9,3] [10] [] t88879 = true := by
  decide +kernel
def t88878 : CertTree := (.conflictDup 1 3 9 11)
theorem t88878_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,6,2,0,10,3] [] [] t88878 = true := by
  decide +kernel
def t88877 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e44831468a41852082902),(417,p 0xb96a48b520528e44831468841842082102),(1250,p 0xa528318c)] [])
theorem t88877_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,6,2,10,0,3] [] [] t88877 = true := by
  decide +kernel
def t88876 : CertTree := (.dual 10001 [(625,p 0xbae5a502d2712930949488c41852082902),(1563,p 0x174c94a02108),(937,p 0xb5282108)] [])
theorem t88876_ok : checkTreeNode 12 85 11 [1,4,9,0,7,10,6,2,0,0,3] [] [] t88876 = true := by
  decide +kernel
def t88875 : CertTree := (.dual 10000 [(1250,p 0x175cb4a0524e4483143188),(1250,p 0xa528318c)] [])
theorem t88875_ok : checkTreeNode 12 85 11 [1,4,9,10,7,0,6,2,0,0,3] [] [] t88875 = true := by
  decide +kernel
def t88874 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t88874_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,6,2,0,0,3] [10] [] t88874 = true := by
  decide +kernel
def t88873 : CertTree := (.conflictDup 7 9 9 11)
theorem t88873_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,6,2,10,9,3] [] [] t88873 = true := by
  decide +kernel
def t88872 : CertTree := (.branch false t125811 [(2,t125812),(4,t125813),(8,t125814)])
theorem t88872_ok : checkTreeNode 12 85 11 [1,4,0,7,0,10,6,2,0,9,3] [] [] t88872 = true := by
  dsimp only [t88872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125811_ok,t125812_ok,t125813_ok,t125814_ok]
  decide +kernel
def t88871 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t88871_ok : checkTreeNode 12 85 11 [1,4,0,7,10,0,6,2,0,9,3] [] [] t88871 = true := by
  decide +kernel
def t88870 : CertTree := (.dual 10000 [(417,p 0x5cb4a05a4e4d120a40a51852882942),(416,p 0x5cb4a05a4e4d118a40a51852882942),(834,p 0x4c94a08962948)] [])
theorem t88870_ok : checkTreeNode 12 85 11 [1,4,10,7,0,0,6,2,0,9,3] [] [] t88870 = true := by
  decide +kernel
def t88869 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t88869_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,6,2,0,9,3] [10] [] t88869 = true := by
  decide +kernel
def t52878 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t52878_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,0,2,6,9,3] [] [] t52878 = true := by
  decide +kernel
def t52877 : CertTree := (.dual 10001 [(417,p 0x172d4916a40b51c990628f34518828c2),(833,p 0x172d4916a40b51c990628b2c418820c2)] [])
theorem t52877_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,9,2,6,0,3] [] [] t52877 = true := by
  decide +kernel
def t52876 : CertTree := (.branch false t88886 [(2,t88887),(3,t88888),(6,t88889),(9,t88890)])
theorem t52876_ok : checkTreeNode 12 85 10 [1,4,0,0,7,9,0,2,6,0,3] [] [] t52876 = true := by
  dsimp only [t52876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88886_ok,t88887_ok,t88888_ok,t88889_ok,t88890_ok]
  decide +kernel
def t52875 : CertTree := (.dual 10000 [(667,p 0x172d4916a4174c831431882c518828c2),(666,p 0x172d4916a413446314318824418820c2),(667,p 0xa528318c)] [])
theorem t52875_ok : checkTreeNode 12 85 10 [1,4,0,9,7,0,0,2,6,0,3] [] [] t52875 = true := by
  decide +kernel
def t52874 : CertTree := (.dual 10002 [(135,p 0x172d4916a4174c931468a41852082902),(1081,p 0x172d4916a41344731468a41842082102),(406,p 0x5cb5245a904d118c5162106)] [])
theorem t52874_ok : checkTreeNode 12 85 10 [1,4,9,0,7,0,0,2,6,0,3] [] [] t52874 = true := by
  decide +kernel
def t52873 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t52873_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,0,2,6,0,3] [9] [] t52873 = true := by
  decide +kernel
def t52872 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t52872_ok : checkTreeNode 12 85 10 [1,4,0,0,0,0,6,2,9,7,3] [] [] t52872 = true := by
  decide +kernel
def t52871 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c44d2c418820c2),(3,p 0x59218c6)] [])
theorem t52871_ok : checkTreeNode 12 85 10 [1,4,0,0,0,9,6,2,0,7,3] [] [] t52871 = true := by
  decide +kernel
def t52870 : CertTree := (.advance 9 11 t88885)
theorem t52870_ok : checkTreeNode 12 85 10 [1,4,0,0,9,0,6,2,0,7,3] [] [] t52870 = true := by
  dsimp only [t52870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88885_ok]
  decide +kernel
def t52869 : CertTree := (.advance 9 11 t88884)
theorem t52869_ok : checkTreeNode 12 85 10 [1,4,0,9,0,0,6,2,0,7,3] [] [] t52869 = true := by
  dsimp only [t52869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88884_ok]
  decide +kernel
def t52868 : CertTree := (.dual 10001 [(385,p 0xb96940b49c8a258a41842082102),(384,p 0xb96940b49c8a258841842082102),(385,p 0xb96940a49c89a58841842082102),(3846,p 0x6962108)] [])
theorem t52868_ok : checkTreeNode 12 85 10 [1,4,9,0,0,0,6,2,0,7,3] [] [] t52868 = true := by
  decide +kernel
def t52867 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t52867_ok : checkTreeNode 12 85 10 [1,4,0,0,0,0,6,2,0,7,3] [9] [] t52867 = true := by
  decide +kernel
def t52866 : CertTree := (.branch false t88879 [(2,t88880),(3,t88881),(5,t88882),(8,t88883)])
theorem t52866_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,6,2,0,9,3] [] [] t52866 = true := by
  dsimp only [t52866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88879_ok,t88880_ok,t88881_ok,t88882_ok,t88883_ok]
  decide +kernel
def t52865 : CertTree := (.dual 10001 [(417,p 0x172d4916a40b51c990628f34518828c2),(833,p 0x172d4916a40b51c990628b2c418820c2)] [])
theorem t52865_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,6,2,9,0,3] [] [] t52865 = true := by
  decide +kernel
def t52864 : CertTree := (.dual 9999 [(172,p 0x175cb4a05a4e292612929134518828c2),(518,p 0xbae5a502d2712930f34518828c2),(172,p 0xbae5a502d2712930f2c518828c2),(517,p 0x2e99294091c318818c2)] [])
theorem t52864_ok : checkTreeNode 12 85 10 [1,4,0,0,7,9,6,2,0,0,3] [] [] t52864 = true := by
  decide +kernel
def t52863 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t52863_ok : checkTreeNode 12 85 10 [1,4,0,9,7,0,6,2,0,0,3] [] [] t52863 = true := by
  decide +kernel
def t52862 : CertTree := (.branch false t88874 [(3,t88875),(5,t88876),(8,t88877),(9,t88878)])
theorem t52862_ok : checkTreeNode 12 85 10 [1,4,9,0,7,0,6,2,0,0,3] [] [] t52862 = true := by
  dsimp only [t52862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88874_ok,t88875_ok,t88876_ok,t88877_ok,t88878_ok]
  decide +kernel
def t52861 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t52861_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,6,2,0,0,3] [9] [] t52861 = true := by
  decide +kernel
def t52860 : CertTree := (.branch false t88869 [(2,t88870),(4,t88871),(5,t88872),(8,t88873)])
theorem t52860_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,6,2,0,9,3] [] [] t52860 = true := by
  dsimp only [t52860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88869_ok,t88870_ok,t88871_ok,t88872_ok,t88873_ok]
  decide +kernel
def t52859 : CertTree := (.dual 10001 [(641,p 0x172d4916a40b51c9a2394834518828c2),(513,p 0x172d4916a40b51c99e29482c418820c2),(384,p 0x2d4a1a294a)] [])
theorem t52859_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,6,2,9,0,3] [] [] t52859 = true := by
  decide +kernel
def t52858 : CertTree := (.dual 10001 [(779,p 0x175cb4a05a4e25262241482c518828c2),(130,p 0x175cb4a0524e25262231482c418820c2),(520,p 0x174c94a0294a24318818c2)] [])
theorem t52858_ok : checkTreeNode 12 85 10 [1,4,0,7,0,9,6,2,0,0,3] [] [] t52858 = true := by
  decide +kernel
def t52857 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t52857_ok : checkTreeNode 12 85 10 [1,4,0,7,9,0,6,2,0,0,3] [] [] t52857 = true := by
  decide +kernel
def t52856 : CertTree := (.dual 9999 [(833,p 0x175cb4a05a4e4d11ca40a51852882942),(834,p 0x174c94a08962948)] [])
theorem t52856_ok : checkTreeNode 12 85 10 [1,4,9,7,0,0,6,2,0,0,3] [] [] t52856 = true := by
  decide +kernel
def t52855 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t52855_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,6,2,0,0,3] [9] [] t52855 = true := by
  decide +kernel
def t27958 : CertTree := (.branch false t52873 [(2,t52874),(3,t52875),(5,t52876),(6,t52877),(9,t52878)])
theorem t27958_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,0,2,6,0,3] [] [] t27958 = true := by
  dsimp only [t27958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52873_ok,t52874_ok,t52875_ok,t52876_ok,t52877_ok,t52878_ok]
  decide +kernel
def t27957 : CertTree := (.branch false t52867 [(2,t52868),(3,t52869),(4,t52870),(5,t52871),(8,t52872)])
theorem t27957_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,6,2,0,7,3] [] [] t27957 = true := by
  dsimp only [t27957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52867_ok,t52868_ok,t52869_ok,t52870_ok,t52871_ok,t52872_ok]
  decide +kernel
def t27956 : CertTree := (.branch false t52861 [(2,t52862),(3,t52863),(5,t52864),(8,t52865),(9,t52866)])
theorem t27956_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,6,2,0,0,3] [] [] t27956 = true := by
  dsimp only [t27956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52861_ok,t52862_ok,t52863_ok,t52864_ok,t52865_ok,t52866_ok]
  decide +kernel
def t27955 : CertTree := (.branch false t52855 [(2,t52856),(4,t52857),(5,t52858),(8,t52859),(9,t52860)])
theorem t27955_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,6,2,0,0,3] [] [] t27955 = true := by
  dsimp only [t27955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52855_ok,t52856_ok,t52857_ok,t52858_ok,t52859_ok,t52860_ok]
  decide +kernel
def t14078 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t14078_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,0,2,6,7,3] [] [] t14078 = true := by
  decide +kernel
def t14077 : CertTree := (.dual 10002 [(194,p 0x2e5a922d4816a39544f34518828c2),(387,p 0x2e5a922d4816a39344f34518828c2),(193,p 0x2e5a922d4816a39344f2c418820c2),(32,p 0x2e5a922d4816a39134b2c418820c2),(194,p 0x2e5a922d4816a39134b24418820c2),(452,p 0xb96a48f34b1c318818c2)] [])
theorem t14077_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,7,2,6,0,3] [] [] t14077 = true := by
  decide +kernel
def t14076 : CertTree := (.dual 10003 [(556,p 0x2e5a922d482649cc44d2c418820c2),(833,p 0x2e5a922d482641cc34d24418820c2),(278,p 0x2e5a922d482641cc34d24318818c2),(1666,p 0x294a)] [])
theorem t14076_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,0,2,6,0,3] [] [] t14076 = true := by
  decide +kernel
def t14075 : CertTree := (.advance 7 9 t27958)
theorem t14075_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,0,2,6,0,3] [] [] t14075 = true := by
  dsimp only [t14075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27958_ok]
  decide +kernel
def t14074 : CertTree := (.dual 9999 [(323,p 0x2e5a922d482e9a2394834518828c2),(322,p 0x2e5a922d482e9a231482c518828c2),(645,p 0x2e5a922d482689a314824418820c2),(968,p 0x294a1a294a)] [])
theorem t14074_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,0,2,6,0,3] [] [] t14074 = true := by
  decide +kernel
def t14073 : CertTree := (.dual 9999 [(1333,p 0x2e5a922d482689e68a41842082102),(667,p 0x2d4a226962108),(667,p 0xa52879a294a)] [])
theorem t14073_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,0,2,6,0,3] [] [] t14073 = true := by
  decide +kernel
def t14072 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d344f34518828c2),(1,p 0x5cb5245a904d13cd2c418820c2),(2,p 0x5cb5245a904513cd24418820c2),(3,p 0x2e5a9244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t14072_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,0,2,6,0,3] [7] [] t14072 = true := by
  decide +kernel
def t14071 : CertTree := (.advance 6 8 t27957)
theorem t14071_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,6,2,0,7,3] [] [] t14071 = true := by
  dsimp only [t14071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27957_ok]
  decide +kernel
def t14070 : CertTree := (.dual 10002 [(194,p 0x2e5a922d4816a39544f34518828c2),(387,p 0x2e5a922d4816a39344f34518828c2),(193,p 0x2e5a922d4816a39344f2c418820c2),(32,p 0x2e5a922d4816a39134b2c418820c2),(194,p 0x2e5a922d4816a39134b24418820c2),(452,p 0xb96a48f34b1c318818c2)] [])
theorem t14070_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,6,2,7,0,3] [] [] t14070 = true := by
  decide +kernel
def t14069 : CertTree := (.dual 9999 [(357,p 0x2eb96940b49c4a4c4512c518828c2),(357,p 0x2eb96940b49c4a4c4512c418820c2),(1429,p 0xba64a503491c318818c2),(1428,p 0xa5282108)] [])
theorem t14069_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,6,2,0,0,3] [] [] t14069 = true := by
  decide +kernel
def t14068 : CertTree := (.advance 6 8 t27956)
theorem t14068_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,6,2,0,0,3] [] [] t14068 = true := by
  dsimp only [t14068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27956_ok]
  decide +kernel
def t14067 : CertTree := (.advance 6 8 t27955)
theorem t14067_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,6,2,0,0,3] [] [] t14067 = true := by
  dsimp only [t14067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27955_ok]
  decide +kernel
def t14066 : CertTree := (.dual 10000 [(227,p 0x2eb96940b49c9a278c41852082902),(682,p 0x2eb96940b49c9a268a41852082902),(455,p 0x174c94a08962108),(909,p 0xb5286962108)] [])
theorem t14066_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,6,2,0,0,3] [] [] t14066 = true := by
  decide +kernel
def t14065 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t14065_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,6,2,0,0,3] [7] [] t14065 = true := by
  decide +kernel
def t6445 : CertTree := (.branch false t14072 [(2,t14073),(3,t14074),(4,t14075),(5,t14076),(6,t14077),(9,t14078)])
theorem t6445_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,2,6,0,3] [] [] t6445 = true := by
  dsimp only [t6445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14072_ok,t14073_ok,t14074_ok,t14075_ok,t14076_ok,t14077_ok,t14078_ok]
  decide +kernel
def t6444 : CertTree := (.branch false t14065 [(2,t14066),(3,t14067),(4,t14068),(5,t14069),(8,t14070),(9,t14071)])
theorem t6444_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,6,2,0,0,3] [] [] t6444 = true := by
  dsimp only [t6444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14065_ok,t14066_ok,t14067_ok,t14068_ok,t14069_ok,t14070_ok,t14071_ok]
  decide +kernel
end Pure12L85
