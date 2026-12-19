import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207465 : CertTree := (.conflictDup 1 4 8 11)
theorem t207465_ok : checkTreeNode 12 85 15 [3,1,12,8,10,9,6,11,14,5,2] [] [] t207465 = true := by
  decide +kernel
def t207464 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t207464_ok : checkTreeNode 12 85 15 [3,1,12,8,10,9,6,11,0,5,2] [14] [] t207464 = true := by
  decide +kernel
def t200367 : CertTree := (.conflictDup 1 4 7 10)
theorem t200367_ok : checkTreeNode 12 85 14 [3,1,13,10,12,9,6,8,11,5,2] [] [] t200367 = true := by
  decide +kernel
def t200366 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t200366_ok : checkTreeNode 12 85 14 [3,1,0,10,12,9,6,8,11,5,2] [13] [] t200366 = true := by
  decide +kernel
def t200365 : CertTree := (.conflictDup 2 4 7 9)
theorem t200365_ok : checkTreeNode 12 85 14 [3,1,11,10,9,0,6,8,13,5,2] [] [] t200365 = true := by
  decide +kernel
def t200364 : CertTree := (.conflictDup 3 5 5 7)
theorem t200364_ok : checkTreeNode 12 85 14 [3,1,11,10,9,13,6,8,0,5,2] [] [] t200364 = true := by
  decide +kernel
def t200363 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200363_ok : checkTreeNode 12 85 14 [3,1,11,10,9,0,6,8,0,5,2] [13] [] t200363 = true := by
  decide +kernel
def t200362 : CertTree := (.conflictDup 2 4 8 11)
theorem t200362_ok : checkTreeNode 12 85 14 [3,1,11,9,10,0,6,8,13,5,2] [] [] t200362 = true := by
  decide +kernel
def t200361 : CertTree := (.conflictDup 3 5 5 7)
theorem t200361_ok : checkTreeNode 12 85 14 [3,1,11,9,10,13,6,8,0,5,2] [] [] t200361 = true := by
  decide +kernel
def t200360 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200360_ok : checkTreeNode 12 85 14 [3,1,11,9,10,0,6,8,0,5,2] [13] [] t200360 = true := by
  decide +kernel
def t200359 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t200359_ok : checkTreeNode 12 85 14 [3,1,11,10,9,8,6,0,13,5,2] [] [] t200359 = true := by
  decide +kernel
def t200358 : CertTree := (.conflictDup 3 5 6 8)
theorem t200358_ok : checkTreeNode 12 85 14 [3,1,11,10,9,8,6,13,0,5,2] [] [] t200358 = true := by
  decide +kernel
def t200357 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t200357_ok : checkTreeNode 12 85 14 [3,1,11,10,9,8,6,0,0,5,2] [13] [] t200357 = true := by
  decide +kernel
def t200356 : CertTree := (.conflictDup 2 4 8 11)
theorem t200356_ok : checkTreeNode 12 85 14 [3,1,11,9,8,0,6,10,13,5,2] [] [] t200356 = true := by
  decide +kernel
def t200355 : CertTree := (.conflictDup 1 5 5 8)
theorem t200355_ok : checkTreeNode 12 85 14 [3,1,11,9,8,13,6,10,0,5,2] [] [] t200355 = true := by
  decide +kernel
def t200354 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200354_ok : checkTreeNode 12 85 14 [3,1,11,9,8,0,6,10,0,5,2] [13] [] t200354 = true := by
  decide +kernel
def t200353 : CertTree := (.branch false t207464 [(8,t207465)])
theorem t200353_ok : checkTreeNode 12 85 14 [3,1,12,8,10,9,6,11,0,5,2] [] [] t200353 = true := by
  dsimp only [t200353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207464_ok,t207465_ok]
  decide +kernel
def t200352 : CertTree := (.conflictDup 1 4 8 11)
theorem t200352_ok : checkTreeNode 12 85 14 [3,1,11,8,9,0,6,10,13,5,2] [] [] t200352 = true := by
  decide +kernel
def t200351 : CertTree := (.conflictDup 1 5 5 8)
theorem t200351_ok : checkTreeNode 12 85 14 [3,1,11,8,9,13,6,10,0,5,2] [] [] t200351 = true := by
  decide +kernel
def t200350 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200350_ok : checkTreeNode 12 85 14 [3,1,11,8,9,0,6,10,0,5,2] [13] [] t200350 = true := by
  decide +kernel
def t183824 : CertTree := (.conflictDup 4 6 8 11)
theorem t183824_ok : checkTreeNode 12 85 13 [3,1,0,11,10,9,6,8,12,5,2] [] [] t183824 = true := by
  decide +kernel
def t183823 : CertTree := (.conflictDup 2 4 5 8)
theorem t183823_ok : checkTreeNode 12 85 13 [3,1,12,11,10,9,6,8,0,5,2] [] [] t183823 = true := by
  decide +kernel
def t183822 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183822_ok : checkTreeNode 12 85 13 [3,1,0,11,10,9,6,8,0,5,2] [12] [] t183822 = true := by
  decide +kernel
def t183821 : CertTree := (.branch false t200366 [(2,t200367)])
theorem t183821_ok : checkTreeNode 12 85 13 [3,1,0,10,12,9,6,8,11,5,2] [] [] t183821 = true := by
  dsimp only [t183821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200366_ok,t200367_ok]
  decide +kernel
def t183820 : CertTree := (.conflictDup 0 3 8 10)
theorem t183820_ok : checkTreeNode 12 85 13 [3,1,12,10,0,9,6,8,11,5,2] [] [] t183820 = true := by
  decide +kernel
def t183819 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183819_ok : checkTreeNode 12 85 13 [3,1,0,10,0,9,6,8,11,5,2] [12] [] t183819 = true := by
  decide +kernel
def t183818 : CertTree := (.conflictDup 4 6 7 9)
theorem t183818_ok : checkTreeNode 12 85 13 [3,1,0,10,11,9,6,8,12,5,2] [] [] t183818 = true := by
  decide +kernel
def t183817 : CertTree := (.conflictDup 1 4 5 8)
theorem t183817_ok : checkTreeNode 12 85 13 [3,1,12,10,11,9,6,8,0,5,2] [] [] t183817 = true := by
  decide +kernel
def t183816 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183816_ok : checkTreeNode 12 85 13 [3,1,0,10,11,9,6,8,0,5,2] [12] [] t183816 = true := by
  decide +kernel
def t183815 : CertTree := (.conflictDup 5 7 7 9)
theorem t183815_ok : checkTreeNode 12 85 13 [3,1,0,11,9,12,6,8,10,5,2] [] [] t183815 = true := by
  decide +kernel
def t183814 : CertTree := (.conflictDup 2 4 7 10)
theorem t183814_ok : checkTreeNode 12 85 13 [3,1,12,11,9,0,6,8,10,5,2] [] [] t183814 = true := by
  decide +kernel
def t183813 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183813_ok : checkTreeNode 12 85 13 [3,1,0,11,9,0,6,8,10,5,2] [12] [] t183813 = true := by
  decide +kernel
def t183812 : CertTree := (.conflictDup 4 6 8 11)
theorem t183812_ok : checkTreeNode 12 85 13 [3,1,0,11,9,10,6,8,12,5,2] [] [] t183812 = true := by
  decide +kernel
def t183811 : CertTree := (.conflictDup 1 4 5 8)
theorem t183811_ok : checkTreeNode 12 85 13 [3,1,12,11,9,10,6,8,0,5,2] [] [] t183811 = true := by
  decide +kernel
def t183810 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183810_ok : checkTreeNode 12 85 13 [3,1,0,11,9,10,6,8,0,5,2] [12] [] t183810 = true := by
  decide +kernel
def t183809 : CertTree := (.conflictDup 3 5 8 11)
theorem t183809_ok : checkTreeNode 12 85 13 [3,1,0,10,9,11,6,8,12,5,2] [] [] t183809 = true := by
  decide +kernel
def t183808 : CertTree := (.conflictDup 0 4 4 7)
theorem t183808_ok : checkTreeNode 12 85 13 [3,1,12,10,9,11,6,8,0,5,2] [] [] t183808 = true := by
  decide +kernel
def t183807 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183807_ok : checkTreeNode 12 85 13 [3,1,0,10,9,11,6,8,0,5,2] [12] [] t183807 = true := by
  decide +kernel
def t183806 : CertTree := (.branch false t200363 [(5,t200364),(8,t200365)])
theorem t183806_ok : checkTreeNode 12 85 13 [3,1,11,10,9,0,6,8,0,5,2] [] [] t183806 = true := by
  dsimp only [t183806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200363_ok,t200364_ok,t200365_ok]
  decide +kernel
def t183805 : CertTree := (.conflictDup 4 6 7 10)
theorem t183805_ok : checkTreeNode 12 85 13 [3,1,0,9,11,12,6,8,10,5,2] [] [] t183805 = true := by
  decide +kernel
def t183804 : CertTree := (.conflictDup 0 4 7 11)
theorem t183804_ok : checkTreeNode 12 85 13 [3,1,12,9,11,0,6,8,10,5,2] [] [] t183804 = true := by
  decide +kernel
def t183803 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183803_ok : checkTreeNode 12 85 13 [3,1,0,9,11,0,6,8,10,5,2] [12] [] t183803 = true := by
  decide +kernel
def t183802 : CertTree := (.conflictDup 4 7 7 11)
theorem t183802_ok : checkTreeNode 12 85 13 [3,1,0,9,11,10,6,8,12,5,2] [] [] t183802 = true := by
  decide +kernel
def t183801 : CertTree := (.conflictDup 0 3 5 7)
theorem t183801_ok : checkTreeNode 12 85 13 [3,1,12,9,11,10,6,8,0,5,2] [] [] t183801 = true := by
  decide +kernel
def t183800 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183800_ok : checkTreeNode 12 85 13 [3,1,0,9,11,10,6,8,0,5,2] [12] [] t183800 = true := by
  decide +kernel
def t183799 : CertTree := (.conflictDup 3 5 8 11)
theorem t183799_ok : checkTreeNode 12 85 13 [3,1,0,9,10,11,6,8,12,5,2] [] [] t183799 = true := by
  decide +kernel
def t183798 : CertTree := (.conflictDup 0 4 5 8)
theorem t183798_ok : checkTreeNode 12 85 13 [3,1,12,9,10,11,6,8,0,5,2] [] [] t183798 = true := by
  decide +kernel
def t183797 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183797_ok : checkTreeNode 12 85 13 [3,1,0,9,10,11,6,8,0,5,2] [12] [] t183797 = true := by
  decide +kernel
def t183796 : CertTree := (.branch false t200360 [(5,t200361),(8,t200362)])
theorem t183796_ok : checkTreeNode 12 85 13 [3,1,11,9,10,0,6,8,0,5,2] [] [] t183796 = true := by
  dsimp only [t183796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200360_ok,t200361_ok,t200362_ok]
  decide +kernel
def t183795 : CertTree := (.conflictDup 3 5 7 9)
theorem t183795_ok : checkTreeNode 12 85 13 [3,1,0,11,10,8,6,9,12,5,2] [] [] t183795 = true := by
  decide +kernel
def t183794 : CertTree := (.conflictDup 2 4 5 8)
theorem t183794_ok : checkTreeNode 12 85 13 [3,1,12,11,10,8,6,9,0,5,2] [] [] t183794 = true := by
  decide +kernel
def t183793 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183793_ok : checkTreeNode 12 85 13 [3,1,0,11,10,8,6,9,0,5,2] [12] [] t183793 = true := by
  decide +kernel
def t183792 : CertTree := (.conflictDup 4 6 7 9)
theorem t183792_ok : checkTreeNode 12 85 13 [3,1,0,10,12,8,6,9,11,5,2] [] [] t183792 = true := by
  decide +kernel
def t183791 : CertTree := (.conflictDup 0 3 8 10)
theorem t183791_ok : checkTreeNode 12 85 13 [3,1,12,10,0,8,6,9,11,5,2] [] [] t183791 = true := by
  decide +kernel
def t183790 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183790_ok : checkTreeNode 12 85 13 [3,1,0,10,0,8,6,9,11,5,2] [12] [] t183790 = true := by
  decide +kernel
def t183789 : CertTree := (.conflictDup 4 6 8 11)
theorem t183789_ok : checkTreeNode 12 85 13 [3,1,0,10,11,8,6,9,12,5,2] [] [] t183789 = true := by
  decide +kernel
def t183788 : CertTree := (.conflictDup 1 4 5 8)
theorem t183788_ok : checkTreeNode 12 85 13 [3,1,12,10,11,8,6,9,0,5,2] [] [] t183788 = true := by
  decide +kernel
def t183787 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183787_ok : checkTreeNode 12 85 13 [3,1,0,10,11,8,6,9,0,5,2] [12] [] t183787 = true := by
  decide +kernel
def t183786 : CertTree := (.conflictDup 4 6 8 10)
theorem t183786_ok : checkTreeNode 12 85 13 [3,1,0,11,9,8,6,10,12,5,2] [] [] t183786 = true := by
  decide +kernel
def t183785 : CertTree := (.conflictDup 0 3 6 8)
theorem t183785_ok : checkTreeNode 12 85 13 [3,1,12,11,9,8,6,10,0,5,2] [] [] t183785 = true := by
  decide +kernel
def t183784 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183784_ok : checkTreeNode 12 85 13 [3,1,0,11,9,8,6,10,0,5,2] [12] [] t183784 = true := by
  decide +kernel
def t183783 : CertTree := (.conflictDup 6 8 8 11)
theorem t183783_ok : checkTreeNode 12 85 13 [3,1,0,10,9,8,6,12,11,5,2] [] [] t183783 = true := by
  decide +kernel
def t183782 : CertTree := (.conflictDup 0 3 8 10)
theorem t183782_ok : checkTreeNode 12 85 13 [3,1,12,10,9,8,6,0,11,5,2] [] [] t183782 = true := by
  decide +kernel
def t183781 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183781_ok : checkTreeNode 12 85 13 [3,1,0,10,9,8,6,0,11,5,2] [12] [] t183781 = true := by
  decide +kernel
def t183780 : CertTree := (.branch false t200357 [(7,t200358),(8,t200359)])
theorem t183780_ok : checkTreeNode 12 85 13 [3,1,11,10,9,8,6,0,0,5,2] [] [] t183780 = true := by
  dsimp only [t183780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200357_ok,t200358_ok,t200359_ok]
  decide +kernel
def t183779 : CertTree := (.conflictDup 3 6 6 9)
theorem t183779_ok : checkTreeNode 12 85 13 [3,1,0,9,11,8,6,12,10,5,2] [] [] t183779 = true := by
  decide +kernel
def t183778 : CertTree := (.conflictDup 0 4 4 7)
theorem t183778_ok : checkTreeNode 12 85 13 [3,1,12,9,11,8,6,0,10,5,2] [] [] t183778 = true := by
  decide +kernel
def t183777 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183777_ok : checkTreeNode 12 85 13 [3,1,0,9,11,8,6,0,10,5,2] [12] [] t183777 = true := by
  decide +kernel
def t183776 : CertTree := (.conflictDup 4 6 8 11)
theorem t183776_ok : checkTreeNode 12 85 13 [3,1,0,9,11,8,6,10,12,5,2] [] [] t183776 = true := by
  decide +kernel
def t183775 : CertTree := (.conflictDup 0 3 6 8)
theorem t183775_ok : checkTreeNode 12 85 13 [3,1,12,9,11,8,6,10,0,5,2] [] [] t183775 = true := by
  decide +kernel
def t183774 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183774_ok : checkTreeNode 12 85 13 [3,1,0,9,11,8,6,10,0,5,2] [12] [] t183774 = true := by
  decide +kernel
def t183773 : CertTree := (.conflictDup 3 5 8 11)
theorem t183773_ok : checkTreeNode 12 85 13 [3,1,0,9,10,8,6,11,12,5,2] [] [] t183773 = true := by
  decide +kernel
def t183772 : CertTree := (.conflictDup 0 4 5 8)
theorem t183772_ok : checkTreeNode 12 85 13 [3,1,12,9,10,8,6,11,0,5,2] [] [] t183772 = true := by
  decide +kernel
def t183771 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183771_ok : checkTreeNode 12 85 13 [3,1,0,9,10,8,6,11,0,5,2] [12] [] t183771 = true := by
  decide +kernel
def t183770 : CertTree := (.conflictDup 4 6 7 9)
theorem t183770_ok : checkTreeNode 12 85 13 [3,1,0,10,8,12,6,11,9,5,2] [] [] t183770 = true := by
  decide +kernel
def t183769 : CertTree := (.conflictDup 0 3 8 11)
theorem t183769_ok : checkTreeNode 12 85 13 [3,1,12,10,8,0,6,11,9,5,2] [] [] t183769 = true := by
  decide +kernel
def t183768 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183768_ok : checkTreeNode 12 85 13 [3,1,0,10,8,0,6,11,9,5,2] [12] [] t183768 = true := by
  decide +kernel
def t183767 : CertTree := (.conflictDup 3 5 6 8)
theorem t183767_ok : checkTreeNode 12 85 13 [3,1,0,10,8,11,6,12,9,5,2] [] [] t183767 = true := by
  decide +kernel
def t183766 : CertTree := (.conflictDup 0 3 8 11)
theorem t183766_ok : checkTreeNode 12 85 13 [3,1,12,10,8,11,6,0,9,5,2] [] [] t183766 = true := by
  decide +kernel
def t183765 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183765_ok : checkTreeNode 12 85 13 [3,1,0,10,8,11,6,0,9,5,2] [12] [] t183765 = true := by
  decide +kernel
def t183764 : CertTree := (.conflictDup 3 5 8 11)
theorem t183764_ok : checkTreeNode 12 85 13 [3,1,0,11,8,10,6,9,12,5,2] [] [] t183764 = true := by
  decide +kernel
def t183763 : CertTree := (.conflictDup 0 3 5 7)
theorem t183763_ok : checkTreeNode 12 85 13 [3,1,12,11,8,10,6,9,0,5,2] [] [] t183763 = true := by
  decide +kernel
def t183762 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183762_ok : checkTreeNode 12 85 13 [3,1,0,11,8,10,6,9,0,5,2] [12] [] t183762 = true := by
  decide +kernel
def t183761 : CertTree := (.conflictDup 4 6 8 11)
theorem t183761_ok : checkTreeNode 12 85 13 [3,1,0,10,8,11,6,9,12,5,2] [] [] t183761 = true := by
  decide +kernel
def t183760 : CertTree := (.conflictDup 0 4 5 8)
theorem t183760_ok : checkTreeNode 12 85 13 [3,1,12,10,8,11,6,9,0,5,2] [] [] t183760 = true := by
  decide +kernel
def t183759 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183759_ok : checkTreeNode 12 85 13 [3,1,0,10,8,11,6,9,0,5,2] [12] [] t183759 = true := by
  decide +kernel
def t183758 : CertTree := (.conflictDup 3 5 8 11)
theorem t183758_ok : checkTreeNode 12 85 13 [3,1,0,11,8,9,6,10,12,5,2] [] [] t183758 = true := by
  decide +kernel
def t183757 : CertTree := (.conflictDup 0 3 6 8)
theorem t183757_ok : checkTreeNode 12 85 13 [3,1,12,11,8,9,6,10,0,5,2] [] [] t183757 = true := by
  decide +kernel
def t183756 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183756_ok : checkTreeNode 12 85 13 [3,1,0,11,8,9,6,10,0,5,2] [12] [] t183756 = true := by
  decide +kernel
def t183755 : CertTree := (.branch false t200354 [(5,t200355),(8,t200356)])
theorem t183755_ok : checkTreeNode 12 85 13 [3,1,11,9,8,0,6,10,0,5,2] [] [] t183755 = true := by
  dsimp only [t183755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200354_ok,t200355_ok,t200356_ok]
  decide +kernel
def t183754 : CertTree := (.conflictDup 3 5 5 7)
theorem t183754_ok : checkTreeNode 12 85 13 [3,1,0,8,10,12,6,11,9,5,2] [] [] t183754 = true := by
  decide +kernel
def t183753 : CertTree := (.conflictDup 0 3 8 11)
theorem t183753_ok : checkTreeNode 12 85 13 [3,1,12,8,10,0,6,11,9,5,2] [] [] t183753 = true := by
  decide +kernel
def t183752 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183752_ok : checkTreeNode 12 85 13 [3,1,0,8,10,0,6,11,9,5,2] [12] [] t183752 = true := by
  decide +kernel
def t183751 : CertTree := (.conflictDup 4 6 7 9)
theorem t183751_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,6,12,9,5,2] [] [] t183751 = true := by
  decide +kernel
def t183750 : CertTree := (.conflictDup 0 3 8 11)
theorem t183750_ok : checkTreeNode 12 85 13 [3,1,12,8,10,11,6,0,9,5,2] [] [] t183750 = true := by
  decide +kernel
def t183749 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183749_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,6,0,9,5,2] [12] [] t183749 = true := by
  decide +kernel
def t183748 : CertTree := (.conflictDup 3 5 8 11)
theorem t183748_ok : checkTreeNode 12 85 13 [3,1,0,8,11,10,6,9,12,5,2] [] [] t183748 = true := by
  decide +kernel
def t183747 : CertTree := (.conflictDup 0 3 5 7)
theorem t183747_ok : checkTreeNode 12 85 13 [3,1,12,8,11,10,6,9,0,5,2] [] [] t183747 = true := by
  decide +kernel
def t183746 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183746_ok : checkTreeNode 12 85 13 [3,1,0,8,11,10,6,9,0,5,2] [12] [] t183746 = true := by
  decide +kernel
def t183745 : CertTree := (.conflictDup 5 7 8 10)
theorem t183745_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,6,9,12,5,2] [] [] t183745 = true := by
  decide +kernel
def t183744 : CertTree := (.conflictDup 1 4 4 6)
theorem t183744_ok : checkTreeNode 12 85 13 [3,1,12,8,10,11,6,9,0,5,2] [] [] t183744 = true := by
  decide +kernel
def t183743 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183743_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,6,9,0,5,2] [12] [] t183743 = true := by
  decide +kernel
def t183742 : CertTree := (.conflictDup 3 5 8 11)
theorem t183742_ok : checkTreeNode 12 85 13 [3,1,0,8,11,9,6,10,12,5,2] [] [] t183742 = true := by
  decide +kernel
def t183741 : CertTree := (.conflictDup 0 3 6 8)
theorem t183741_ok : checkTreeNode 12 85 13 [3,1,12,8,11,9,6,10,0,5,2] [] [] t183741 = true := by
  decide +kernel
def t183740 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183740_ok : checkTreeNode 12 85 13 [3,1,0,8,11,9,6,10,0,5,2] [12] [] t183740 = true := by
  decide +kernel
def t183739 : CertTree := (.conflictDup 4 6 8 11)
theorem t183739_ok : checkTreeNode 12 85 13 [3,1,0,8,10,9,6,11,12,5,2] [] [] t183739 = true := by
  decide +kernel
def t183738 : CertTree := (.advance 1 3 t200353)
theorem t183738_ok : checkTreeNode 12 85 13 [3,1,12,8,10,9,6,11,0,5,2] [] [] t183738 = true := by
  dsimp only [t183738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200353_ok]
  decide +kernel
def t183737 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183737_ok : checkTreeNode 12 85 13 [3,1,0,8,10,9,6,11,0,5,2] [12] [] t183737 = true := by
  decide +kernel
def t183736 : CertTree := (.branch false t200350 [(5,t200351),(8,t200352)])
theorem t183736_ok : checkTreeNode 12 85 13 [3,1,11,8,9,0,6,10,0,5,2] [] [] t183736 = true := by
  dsimp only [t183736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200350_ok,t200351_ok,t200352_ok]
  decide +kernel
def t154026 : CertTree := (.conflictDup 4 6 7 9)
theorem t154026_ok : checkTreeNode 12 85 12 [3,1,0,0,10,9,6,8,11,5,2] [] [] t154026 = true := by
  decide +kernel
def t154025 : CertTree := (.branch false t183822 [(2,t183823),(8,t183824)])
theorem t154025_ok : checkTreeNode 12 85 12 [3,1,0,11,10,9,6,8,0,5,2] [] [] t154025 = true := by
  dsimp only [t154025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183822_ok,t183823_ok,t183824_ok]
  decide +kernel
def t154024 : CertTree := (.conflictDup 0 3 5 7)
theorem t154024_ok : checkTreeNode 12 85 12 [3,1,11,0,10,9,6,8,0,5,2] [] [] t154024 = true := by
  decide +kernel
def t154023 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154023_ok : checkTreeNode 12 85 12 [3,1,0,0,10,9,6,8,0,5,2] [11] [] t154023 = true := by
  decide +kernel
def t154022 : CertTree := (.branch false t183819 [(2,t183820),(4,t183821)])
theorem t154022_ok : checkTreeNode 12 85 12 [3,1,0,10,0,9,6,8,11,5,2] [] [] t154022 = true := by
  dsimp only [t154022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183819_ok,t183820_ok,t183821_ok]
  decide +kernel
def t154021 : CertTree := (.branch false t183816 [(2,t183817),(8,t183818)])
theorem t154021_ok : checkTreeNode 12 85 12 [3,1,0,10,11,9,6,8,0,5,2] [] [] t154021 = true := by
  dsimp only [t154021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183816_ok,t183817_ok,t183818_ok]
  decide +kernel
def t154020 : CertTree := (.conflictDup 0 3 5 7)
theorem t154020_ok : checkTreeNode 12 85 12 [3,1,11,10,0,9,6,8,0,5,2] [] [] t154020 = true := by
  decide +kernel
def t154019 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154019_ok : checkTreeNode 12 85 12 [3,1,0,10,0,9,6,8,0,5,2] [11] [] t154019 = true := by
  decide +kernel
def t154018 : CertTree := (.conflictDup 5 7 8 11)
theorem t154018_ok : checkTreeNode 12 85 12 [3,1,0,0,9,11,6,8,10,5,2] [] [] t154018 = true := by
  decide +kernel
def t154017 : CertTree := (.branch false t183813 [(2,t183814),(5,t183815)])
theorem t154017_ok : checkTreeNode 12 85 12 [3,1,0,11,9,0,6,8,10,5,2] [] [] t154017 = true := by
  dsimp only [t154017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183813_ok,t183814_ok,t183815_ok]
  decide +kernel
def t154016 : CertTree := (.conflictDup 0 3 8 10)
theorem t154016_ok : checkTreeNode 12 85 12 [3,1,11,0,9,0,6,8,10,5,2] [] [] t154016 = true := by
  decide +kernel
def t154015 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t154015_ok : checkTreeNode 12 85 12 [3,1,0,0,9,0,6,8,10,5,2] [11] [] t154015 = true := by
  decide +kernel
def t154014 : CertTree := (.conflictDup 5 7 8 10)
theorem t154014_ok : checkTreeNode 12 85 12 [3,1,0,0,9,10,6,8,11,5,2] [] [] t154014 = true := by
  decide +kernel
def t154013 : CertTree := (.branch false t183810 [(2,t183811),(8,t183812)])
theorem t154013_ok : checkTreeNode 12 85 12 [3,1,0,11,9,10,6,8,0,5,2] [] [] t154013 = true := by
  dsimp only [t154013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183810_ok,t183811_ok,t183812_ok]
  decide +kernel
def t154012 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t154012_ok : checkTreeNode 12 85 12 [3,1,11,0,9,10,6,8,0,5,2] [] [] t154012 = true := by
  decide +kernel
def t154011 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154011_ok : checkTreeNode 12 85 12 [3,1,0,0,9,10,6,8,0,5,2] [11] [] t154011 = true := by
  decide +kernel
def t154010 : CertTree := (.conflictDup 3 5 7 9)
theorem t154010_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,6,8,11,5,2] [] [] t154010 = true := by
  decide +kernel
def t154009 : CertTree := (.branch false t183807 [(2,t183808),(8,t183809)])
theorem t154009_ok : checkTreeNode 12 85 12 [3,1,0,10,9,11,6,8,0,5,2] [] [] t154009 = true := by
  dsimp only [t154009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183807_ok,t183808_ok,t183809_ok]
  decide +kernel
def t154008 : CertTree := (.advance 1 3 t183806)
theorem t154008_ok : checkTreeNode 12 85 12 [3,1,11,10,9,0,6,8,0,5,2] [] [] t154008 = true := by
  dsimp only [t154008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183806_ok]
  decide +kernel
def t154007 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154007_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,6,8,0,5,2] [11] [] t154007 = true := by
  decide +kernel
def t154006 : CertTree := (.conflictDup 5 7 8 11)
theorem t154006_ok : checkTreeNode 12 85 12 [3,1,0,9,0,11,6,8,10,5,2] [] [] t154006 = true := by
  decide +kernel
def t154005 : CertTree := (.branch false t183803 [(2,t183804),(5,t183805)])
theorem t154005_ok : checkTreeNode 12 85 12 [3,1,0,9,11,0,6,8,10,5,2] [] [] t154005 = true := by
  dsimp only [t154005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183803_ok,t183804_ok,t183805_ok]
  decide +kernel
def t154004 : CertTree := (.conflictDup 0 3 8 10)
theorem t154004_ok : checkTreeNode 12 85 12 [3,1,11,9,0,0,6,8,10,5,2] [] [] t154004 = true := by
  decide +kernel
def t154003 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t154003_ok : checkTreeNode 12 85 12 [3,1,0,9,0,0,6,8,10,5,2] [11] [] t154003 = true := by
  decide +kernel
def t154002 : CertTree := (.conflictDup 5 7 8 10)
theorem t154002_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,6,8,11,5,2] [] [] t154002 = true := by
  decide +kernel
def t154001 : CertTree := (.branch false t183800 [(2,t183801),(8,t183802)])
theorem t154001_ok : checkTreeNode 12 85 12 [3,1,0,9,11,10,6,8,0,5,2] [] [] t154001 = true := by
  dsimp only [t154001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183800_ok,t183801_ok,t183802_ok]
  decide +kernel
def t154000 : CertTree := (.conflictDup 0 4 5 8)
theorem t154000_ok : checkTreeNode 12 85 12 [3,1,11,9,0,10,6,8,0,5,2] [] [] t154000 = true := by
  decide +kernel
def t153999 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153999_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,6,8,0,5,2] [11] [] t153999 = true := by
  decide +kernel
def t153998 : CertTree := (.conflictDup 3 5 7 9)
theorem t153998_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,6,8,11,5,2] [] [] t153998 = true := by
  decide +kernel
def t153997 : CertTree := (.branch false t183797 [(2,t183798),(8,t183799)])
theorem t153997_ok : checkTreeNode 12 85 12 [3,1,0,9,10,11,6,8,0,5,2] [] [] t153997 = true := by
  dsimp only [t153997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183797_ok,t183798_ok,t183799_ok]
  decide +kernel
def t153996 : CertTree := (.advance 1 3 t183796)
theorem t153996_ok : checkTreeNode 12 85 12 [3,1,11,9,10,0,6,8,0,5,2] [] [] t153996 = true := by
  dsimp only [t153996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183796_ok]
  decide +kernel
def t153995 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153995_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,6,8,0,5,2] [11] [] t153995 = true := by
  decide +kernel
def t153994 : CertTree := (.conflictDup 4 6 8 11)
theorem t153994_ok : checkTreeNode 12 85 12 [3,1,0,0,10,8,6,9,11,5,2] [] [] t153994 = true := by
  decide +kernel
def t153993 : CertTree := (.branch false t183793 [(2,t183794),(8,t183795)])
theorem t153993_ok : checkTreeNode 12 85 12 [3,1,0,11,10,8,6,9,0,5,2] [] [] t153993 = true := by
  dsimp only [t153993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183793_ok,t183794_ok,t183795_ok]
  decide +kernel
def t153992 : CertTree := (.conflictDup 0 3 6 8)
theorem t153992_ok : checkTreeNode 12 85 12 [3,1,11,0,10,8,6,9,0,5,2] [] [] t153992 = true := by
  decide +kernel
def t153991 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153991_ok : checkTreeNode 12 85 12 [3,1,0,0,10,8,6,9,0,5,2] [11] [] t153991 = true := by
  decide +kernel
def t153990 : CertTree := (.branch false t183790 [(2,t183791),(4,t183792)])
theorem t153990_ok : checkTreeNode 12 85 12 [3,1,0,10,0,8,6,9,11,5,2] [] [] t153990 = true := by
  dsimp only [t153990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183790_ok,t183791_ok,t183792_ok]
  decide +kernel
def t153989 : CertTree := (.branch false t183787 [(2,t183788),(8,t183789)])
theorem t153989_ok : checkTreeNode 12 85 12 [3,1,0,10,11,8,6,9,0,5,2] [] [] t153989 = true := by
  dsimp only [t153989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183787_ok,t183788_ok,t183789_ok]
  decide +kernel
def t153988 : CertTree := (.conflictDup 0 3 6 8)
theorem t153988_ok : checkTreeNode 12 85 12 [3,1,11,10,0,8,6,9,0,5,2] [] [] t153988 = true := by
  decide +kernel
def t153987 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153987_ok : checkTreeNode 12 85 12 [3,1,0,10,0,8,6,9,0,5,2] [11] [] t153987 = true := by
  decide +kernel
def t153986 : CertTree := (.conflictDup 6 8 8 10)
theorem t153986_ok : checkTreeNode 12 85 12 [3,1,0,0,9,8,6,10,11,5,2] [] [] t153986 = true := by
  decide +kernel
def t153985 : CertTree := (.branch false t183784 [(2,t183785),(8,t183786)])
theorem t153985_ok : checkTreeNode 12 85 12 [3,1,0,11,9,8,6,10,0,5,2] [] [] t153985 = true := by
  dsimp only [t153985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183784_ok,t183785_ok,t183786_ok]
  decide +kernel
def t153984 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t153984_ok : checkTreeNode 12 85 12 [3,1,11,0,9,8,6,10,0,5,2] [] [] t153984 = true := by
  decide +kernel
def t153983 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153983_ok : checkTreeNode 12 85 12 [3,1,0,0,9,8,6,10,0,5,2] [11] [] t153983 = true := by
  decide +kernel
def t153982 : CertTree := (.branch false t183781 [(2,t183782),(7,t183783)])
theorem t153982_ok : checkTreeNode 12 85 12 [3,1,0,10,9,8,6,0,11,5,2] [] [] t153982 = true := by
  dsimp only [t153982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183781_ok,t183782_ok,t183783_ok]
  decide +kernel
def t153981 : CertTree := (.conflictDup 4 6 6 8)
theorem t153981_ok : checkTreeNode 12 85 12 [3,1,0,10,9,8,6,11,0,5,2] [] [] t153981 = true := by
  decide +kernel
def t153980 : CertTree := (.advance 1 3 t183780)
theorem t153980_ok : checkTreeNode 12 85 12 [3,1,11,10,9,8,6,0,0,5,2] [] [] t153980 = true := by
  dsimp only [t153980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183780_ok]
  decide +kernel
def t153979 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153979_ok : checkTreeNode 12 85 12 [3,1,0,10,9,8,6,0,0,5,2] [11] [] t153979 = true := by
  decide +kernel
def t153978 : CertTree := (.conflictDup 6 8 8 11)
theorem t153978_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,6,11,10,5,2] [] [] t153978 = true := by
  decide +kernel
def t153977 : CertTree := (.branch false t183777 [(2,t183778),(7,t183779)])
theorem t153977_ok : checkTreeNode 12 85 12 [3,1,0,9,11,8,6,0,10,5,2] [] [] t153977 = true := by
  dsimp only [t153977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183777_ok,t183778_ok,t183779_ok]
  decide +kernel
def t153976 : CertTree := (.conflictDup 0 3 8 10)
theorem t153976_ok : checkTreeNode 12 85 12 [3,1,11,9,0,8,6,0,10,5,2] [] [] t153976 = true := by
  decide +kernel
def t153975 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t153975_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,6,0,10,5,2] [11] [] t153975 = true := by
  decide +kernel
def t153974 : CertTree := (.conflictDup 6 8 8 10)
theorem t153974_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,6,10,11,5,2] [] [] t153974 = true := by
  decide +kernel
def t153973 : CertTree := (.branch false t183774 [(2,t183775),(8,t183776)])
theorem t153973_ok : checkTreeNode 12 85 12 [3,1,0,9,11,8,6,10,0,5,2] [] [] t153973 = true := by
  dsimp only [t153973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183774_ok,t183775_ok,t183776_ok]
  decide +kernel
def t153972 : CertTree := (.conflictDup 0 4 5 8)
theorem t153972_ok : checkTreeNode 12 85 12 [3,1,11,9,0,8,6,10,0,5,2] [] [] t153972 = true := by
  decide +kernel
def t153971 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153971_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,6,10,0,5,2] [11] [] t153971 = true := by
  decide +kernel
def t153970 : CertTree := (.conflictDup 4 6 8 11)
theorem t153970_ok : checkTreeNode 12 85 12 [3,1,0,9,10,8,6,0,11,5,2] [] [] t153970 = true := by
  decide +kernel
def t153969 : CertTree := (.branch false t183771 [(2,t183772),(8,t183773)])
theorem t153969_ok : checkTreeNode 12 85 12 [3,1,0,9,10,8,6,11,0,5,2] [] [] t153969 = true := by
  dsimp only [t153969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183771_ok,t183772_ok,t183773_ok]
  decide +kernel
def t153968 : CertTree := (.conflictDup 0 4 4 7)
theorem t153968_ok : checkTreeNode 12 85 12 [3,1,11,9,10,8,6,0,0,5,2] [] [] t153968 = true := by
  decide +kernel
def t153967 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153967_ok : checkTreeNode 12 85 12 [3,1,0,9,10,8,6,0,0,5,2] [11] [] t153967 = true := by
  decide +kernel
def t153966 : CertTree := (.branch false t183768 [(2,t183769),(5,t183770)])
theorem t153966_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,6,11,9,5,2] [] [] t153966 = true := by
  dsimp only [t153966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183768_ok,t183769_ok,t183770_ok]
  decide +kernel
def t153965 : CertTree := (.branch false t183765 [(2,t183766),(7,t183767)])
theorem t153965_ok : checkTreeNode 12 85 12 [3,1,0,10,8,11,6,0,9,5,2] [] [] t153965 = true := by
  dsimp only [t153965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183765_ok,t183766_ok,t183767_ok]
  decide +kernel
def t153964 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t153964_ok : checkTreeNode 12 85 12 [3,1,11,10,8,0,6,0,9,5,2] [] [] t153964 = true := by
  decide +kernel
def t153963 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t153963_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,6,0,9,5,2] [11] [] t153963 = true := by
  decide +kernel
def t153962 : CertTree := (.conflictDup 4 6 8 11)
theorem t153962_ok : checkTreeNode 12 85 12 [3,1,0,0,8,10,6,9,11,5,2] [] [] t153962 = true := by
  decide +kernel
def t153961 : CertTree := (.branch false t183762 [(2,t183763),(8,t183764)])
theorem t153961_ok : checkTreeNode 12 85 12 [3,1,0,11,8,10,6,9,0,5,2] [] [] t153961 = true := by
  dsimp only [t153961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183762_ok,t183763_ok,t183764_ok]
  decide +kernel
def t153960 : CertTree := (.conflictDup 0 3 6 8)
theorem t153960_ok : checkTreeNode 12 85 12 [3,1,11,0,8,10,6,9,0,5,2] [] [] t153960 = true := by
  decide +kernel
def t153959 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153959_ok : checkTreeNode 12 85 12 [3,1,0,0,8,10,6,9,0,5,2] [11] [] t153959 = true := by
  decide +kernel
def t153958 : CertTree := (.conflictDup 3 5 8 11)
theorem t153958_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,6,9,11,5,2] [] [] t153958 = true := by
  decide +kernel
def t153957 : CertTree := (.branch false t183759 [(2,t183760),(8,t183761)])
theorem t153957_ok : checkTreeNode 12 85 12 [3,1,0,10,8,11,6,9,0,5,2] [] [] t153957 = true := by
  dsimp only [t153957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183759_ok,t183760_ok,t183761_ok]
  decide +kernel
def t153956 : CertTree := (.conflictDup 0 3 6 8)
theorem t153956_ok : checkTreeNode 12 85 12 [3,1,11,10,8,0,6,9,0,5,2] [] [] t153956 = true := by
  decide +kernel
def t153955 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153955_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,6,9,0,5,2] [11] [] t153955 = true := by
  decide +kernel
def t153954 : CertTree := (.conflictDup 6 8 8 10)
theorem t153954_ok : checkTreeNode 12 85 12 [3,1,0,0,8,9,6,10,11,5,2] [] [] t153954 = true := by
  decide +kernel
def t153953 : CertTree := (.branch false t183756 [(2,t183757),(8,t183758)])
theorem t153953_ok : checkTreeNode 12 85 12 [3,1,0,11,8,9,6,10,0,5,2] [] [] t153953 = true := by
  dsimp only [t153953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183756_ok,t183757_ok,t183758_ok]
  decide +kernel
def t153952 : CertTree := (.conflictDup 0 3 5 7)
theorem t153952_ok : checkTreeNode 12 85 12 [3,1,11,0,8,9,6,10,0,5,2] [] [] t153952 = true := by
  decide +kernel
def t153951 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153951_ok : checkTreeNode 12 85 12 [3,1,0,0,8,9,6,10,0,5,2] [11] [] t153951 = true := by
  decide +kernel
def t153950 : CertTree := (.conflictDup 3 5 8 11)
theorem t153950_ok : checkTreeNode 12 85 12 [3,1,0,10,8,9,6,0,11,5,2] [] [] t153950 = true := by
  decide +kernel
def t153949 : CertTree := (.conflictDup 4 6 6 8)
theorem t153949_ok : checkTreeNode 12 85 12 [3,1,0,10,8,9,6,11,0,5,2] [] [] t153949 = true := by
  decide +kernel
def t153948 : CertTree := (.conflictDup 0 3 5 7)
theorem t153948_ok : checkTreeNode 12 85 12 [3,1,11,10,8,9,6,0,0,5,2] [] [] t153948 = true := by
  decide +kernel
def t153947 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153947_ok : checkTreeNode 12 85 12 [3,1,0,10,8,9,6,0,0,5,2] [11] [] t153947 = true := by
  decide +kernel
def t153946 : CertTree := (.conflictDup 6 8 8 10)
theorem t153946_ok : checkTreeNode 12 85 12 [3,1,0,9,8,0,6,10,11,5,2] [] [] t153946 = true := by
  decide +kernel
def t153945 : CertTree := (.conflictDup 3 5 5 7)
theorem t153945_ok : checkTreeNode 12 85 12 [3,1,0,9,8,11,6,10,0,5,2] [] [] t153945 = true := by
  decide +kernel
def t153944 : CertTree := (.advance 1 3 t183755)
theorem t153944_ok : checkTreeNode 12 85 12 [3,1,11,9,8,0,6,10,0,5,2] [] [] t153944 = true := by
  dsimp only [t153944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183755_ok]
  decide +kernel
def t153943 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153943_ok : checkTreeNode 12 85 12 [3,1,0,9,8,0,6,10,0,5,2] [11] [] t153943 = true := by
  decide +kernel
def t153942 : CertTree := (.conflictDup 4 6 8 11)
theorem t153942_ok : checkTreeNode 12 85 12 [3,1,0,9,8,10,6,0,11,5,2] [] [] t153942 = true := by
  decide +kernel
def t153941 : CertTree := (.conflictDup 3 5 6 8)
theorem t153941_ok : checkTreeNode 12 85 12 [3,1,0,9,8,10,6,11,0,5,2] [] [] t153941 = true := by
  decide +kernel
def t153940 : CertTree := (.conflictDup 0 4 4 7)
theorem t153940_ok : checkTreeNode 12 85 12 [3,1,11,9,8,10,6,0,0,5,2] [] [] t153940 = true := by
  decide +kernel
def t153939 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153939_ok : checkTreeNode 12 85 12 [3,1,0,9,8,10,6,0,0,5,2] [11] [] t153939 = true := by
  decide +kernel
def t153938 : CertTree := (.branch false t183752 [(2,t183753),(5,t183754)])
theorem t153938_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,6,11,9,5,2] [] [] t153938 = true := by
  dsimp only [t153938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183752_ok,t183753_ok,t183754_ok]
  decide +kernel
def t153937 : CertTree := (.branch false t183749 [(2,t183750),(7,t183751)])
theorem t153937_ok : checkTreeNode 12 85 12 [3,1,0,8,10,11,6,0,9,5,2] [] [] t153937 = true := by
  dsimp only [t153937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183749_ok,t183750_ok,t183751_ok]
  decide +kernel
def t153936 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t153936_ok : checkTreeNode 12 85 12 [3,1,11,8,10,0,6,0,9,5,2] [] [] t153936 = true := by
  decide +kernel
def t153935 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t153935_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,6,0,9,5,2] [11] [] t153935 = true := by
  decide +kernel
def t153934 : CertTree := (.conflictDup 5 7 8 10)
theorem t153934_ok : checkTreeNode 12 85 12 [3,1,0,8,0,10,6,9,11,5,2] [] [] t153934 = true := by
  decide +kernel
def t153933 : CertTree := (.branch false t183746 [(2,t183747),(8,t183748)])
theorem t153933_ok : checkTreeNode 12 85 12 [3,1,0,8,11,10,6,9,0,5,2] [] [] t153933 = true := by
  dsimp only [t153933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183746_ok,t183747_ok,t183748_ok]
  decide +kernel
def t153932 : CertTree := (.conflictDup 0 3 6 8)
theorem t153932_ok : checkTreeNode 12 85 12 [3,1,11,8,0,10,6,9,0,5,2] [] [] t153932 = true := by
  decide +kernel
def t153931 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153931_ok : checkTreeNode 12 85 12 [3,1,0,8,0,10,6,9,0,5,2] [11] [] t153931 = true := by
  decide +kernel
def t153930 : CertTree := (.conflictDup 3 5 8 11)
theorem t153930_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,6,9,11,5,2] [] [] t153930 = true := by
  decide +kernel
def t153929 : CertTree := (.branch false t183743 [(2,t183744),(8,t183745)])
theorem t153929_ok : checkTreeNode 12 85 12 [3,1,0,8,10,11,6,9,0,5,2] [] [] t153929 = true := by
  dsimp only [t153929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183743_ok,t183744_ok,t183745_ok]
  decide +kernel
def t153928 : CertTree := (.conflictDup 0 3 6 8)
theorem t153928_ok : checkTreeNode 12 85 12 [3,1,11,8,10,0,6,9,0,5,2] [] [] t153928 = true := by
  decide +kernel
def t153927 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153927_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,6,9,0,5,2] [11] [] t153927 = true := by
  decide +kernel
def t153926 : CertTree := (.conflictDup 6 8 8 10)
theorem t153926_ok : checkTreeNode 12 85 12 [3,1,0,8,0,9,6,10,11,5,2] [] [] t153926 = true := by
  decide +kernel
def t153925 : CertTree := (.branch false t183740 [(2,t183741),(8,t183742)])
theorem t153925_ok : checkTreeNode 12 85 12 [3,1,0,8,11,9,6,10,0,5,2] [] [] t153925 = true := by
  dsimp only [t153925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183740_ok,t183741_ok,t183742_ok]
  decide +kernel
def t153924 : CertTree := (.conflictDup 0 3 5 7)
theorem t153924_ok : checkTreeNode 12 85 12 [3,1,11,8,0,9,6,10,0,5,2] [] [] t153924 = true := by
  decide +kernel
def t153923 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153923_ok : checkTreeNode 12 85 12 [3,1,0,8,0,9,6,10,0,5,2] [11] [] t153923 = true := by
  decide +kernel
def t153922 : CertTree := (.conflictDup 3 5 8 11)
theorem t153922_ok : checkTreeNode 12 85 12 [3,1,0,8,10,9,6,0,11,5,2] [] [] t153922 = true := by
  decide +kernel
def t153921 : CertTree := (.branch false t183737 [(2,t183738),(8,t183739)])
theorem t153921_ok : checkTreeNode 12 85 12 [3,1,0,8,10,9,6,11,0,5,2] [] [] t153921 = true := by
  dsimp only [t153921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183737_ok,t183738_ok,t183739_ok]
  decide +kernel
def t153920 : CertTree := (.conflictDup 0 3 5 7)
theorem t153920_ok : checkTreeNode 12 85 12 [3,1,11,8,10,9,6,0,0,5,2] [] [] t153920 = true := by
  decide +kernel
def t153919 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153919_ok : checkTreeNode 12 85 12 [3,1,0,8,10,9,6,0,0,5,2] [11] [] t153919 = true := by
  decide +kernel
def t153918 : CertTree := (.conflictDup 6 8 8 10)
theorem t153918_ok : checkTreeNode 12 85 12 [3,1,0,8,9,0,6,10,11,5,2] [] [] t153918 = true := by
  decide +kernel
def t153917 : CertTree := (.conflictDup 3 5 5 7)
theorem t153917_ok : checkTreeNode 12 85 12 [3,1,0,8,9,11,6,10,0,5,2] [] [] t153917 = true := by
  decide +kernel
def t153916 : CertTree := (.advance 1 3 t183736)
theorem t153916_ok : checkTreeNode 12 85 12 [3,1,11,8,9,0,6,10,0,5,2] [] [] t153916 = true := by
  dsimp only [t153916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183736_ok]
  decide +kernel
def t153915 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153915_ok : checkTreeNode 12 85 12 [3,1,0,8,9,0,6,10,0,5,2] [11] [] t153915 = true := by
  decide +kernel
def t153914 : CertTree := (.conflictDup 5 7 8 10)
theorem t153914_ok : checkTreeNode 12 85 12 [3,1,0,8,9,10,6,0,11,5,2] [] [] t153914 = true := by
  decide +kernel
def t153913 : CertTree := (.conflictDup 3 5 6 8)
theorem t153913_ok : checkTreeNode 12 85 12 [3,1,0,8,9,10,6,11,0,5,2] [] [] t153913 = true := by
  decide +kernel
def t153912 : CertTree := (.conflictDup 2 4 4 6)
theorem t153912_ok : checkTreeNode 12 85 12 [3,1,11,8,9,10,6,0,0,5,2] [] [] t153912 = true := by
  decide +kernel
def t153911 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153911_ok : checkTreeNode 12 85 12 [3,1,0,8,9,10,6,0,0,5,2] [11] [] t153911 = true := by
  decide +kernel
def t114249 : CertTree := (.conflictDup 5 7 8 10)
theorem t114249_ok : checkTreeNode 12 85 11 [3,1,0,0,0,9,6,8,10,5,2] [] [] t114249 = true := by
  decide +kernel
def t114248 : CertTree := (.branch false t154023 [(2,t154024),(3,t154025),(8,t154026)])
theorem t114248_ok : checkTreeNode 12 85 11 [3,1,0,0,10,9,6,8,0,5,2] [] [] t114248 = true := by
  dsimp only [t114248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154023_ok,t154024_ok,t154025_ok,t154026_ok]
  decide +kernel
def t114247 : CertTree := (.branch false t154019 [(2,t154020),(4,t154021),(8,t154022)])
theorem t114247_ok : checkTreeNode 12 85 11 [3,1,0,10,0,9,6,8,0,5,2] [] [] t114247 = true := by
  dsimp only [t114247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154019_ok,t154020_ok,t154021_ok,t154022_ok]
  decide +kernel
def t114246 : CertTree := (.conflictDup 0 3 6 8)
theorem t114246_ok : checkTreeNode 12 85 11 [3,1,10,0,0,9,6,8,0,5,2] [] [] t114246 = true := by
  decide +kernel
def t114245 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t114245_ok : checkTreeNode 12 85 11 [3,1,0,0,0,9,6,8,0,5,2] [10] [] t114245 = true := by
  decide +kernel
def t114244 : CertTree := (.branch false t154015 [(2,t154016),(3,t154017),(5,t154018)])
theorem t114244_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,6,8,10,5,2] [] [] t114244 = true := by
  dsimp only [t114244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154015_ok,t154016_ok,t154017_ok,t154018_ok]
  decide +kernel
def t114243 : CertTree := (.branch false t154011 [(2,t154012),(3,t154013),(8,t154014)])
theorem t114243_ok : checkTreeNode 12 85 11 [3,1,0,0,9,10,6,8,0,5,2] [] [] t114243 = true := by
  dsimp only [t114243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154011_ok,t154012_ok,t154013_ok,t154014_ok]
  decide +kernel
def t114242 : CertTree := (.branch false t154007 [(2,t154008),(5,t154009),(8,t154010)])
theorem t114242_ok : checkTreeNode 12 85 11 [3,1,0,10,9,0,6,8,0,5,2] [] [] t114242 = true := by
  dsimp only [t114242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154007_ok,t154008_ok,t154009_ok,t154010_ok]
  decide +kernel
def t114241 : CertTree := (.conflictDup 0 3 6 8)
theorem t114241_ok : checkTreeNode 12 85 11 [3,1,10,0,9,0,6,8,0,5,2] [] [] t114241 = true := by
  decide +kernel
def t114240 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t114240_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,6,8,0,5,2] [10] [] t114240 = true := by
  decide +kernel
def t114239 : CertTree := (.branch false t154003 [(2,t154004),(4,t154005),(5,t154006)])
theorem t114239_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,6,8,10,5,2] [] [] t114239 = true := by
  dsimp only [t114239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154003_ok,t154004_ok,t154005_ok,t154006_ok]
  decide +kernel
def t114238 : CertTree := (.branch false t153999 [(2,t154000),(4,t154001),(8,t154002)])
theorem t114238_ok : checkTreeNode 12 85 11 [3,1,0,9,0,10,6,8,0,5,2] [] [] t114238 = true := by
  dsimp only [t114238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153999_ok,t154000_ok,t154001_ok,t154002_ok]
  decide +kernel
def t114237 : CertTree := (.branch false t153995 [(2,t153996),(5,t153997),(8,t153998)])
theorem t114237_ok : checkTreeNode 12 85 11 [3,1,0,9,10,0,6,8,0,5,2] [] [] t114237 = true := by
  dsimp only [t114237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153995_ok,t153996_ok,t153997_ok,t153998_ok]
  decide +kernel
def t114236 : CertTree := (.conflictDup 0 3 6 8)
theorem t114236_ok : checkTreeNode 12 85 11 [3,1,10,9,0,0,6,8,0,5,2] [] [] t114236 = true := by
  decide +kernel
def t114235 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t114235_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,6,8,0,5,2] [10] [] t114235 = true := by
  decide +kernel
def t114234 : CertTree := (.conflictDup 6 8 8 10)
theorem t114234_ok : checkTreeNode 12 85 11 [3,1,0,0,0,8,6,9,10,5,2] [] [] t114234 = true := by
  decide +kernel
def t114233 : CertTree := (.branch false t153991 [(2,t153992),(3,t153993),(8,t153994)])
theorem t114233_ok : checkTreeNode 12 85 11 [3,1,0,0,10,8,6,9,0,5,2] [] [] t114233 = true := by
  dsimp only [t114233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153991_ok,t153992_ok,t153993_ok,t153994_ok]
  decide +kernel
def t114232 : CertTree := (.branch false t153987 [(2,t153988),(4,t153989),(8,t153990)])
theorem t114232_ok : checkTreeNode 12 85 11 [3,1,0,10,0,8,6,9,0,5,2] [] [] t114232 = true := by
  dsimp only [t114232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153987_ok,t153988_ok,t153989_ok,t153990_ok]
  decide +kernel
def t114231 : CertTree := (.conflictDup 0 3 5 7)
theorem t114231_ok : checkTreeNode 12 85 11 [3,1,10,0,0,8,6,9,0,5,2] [] [] t114231 = true := by
  decide +kernel
def t114230 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t114230_ok : checkTreeNode 12 85 11 [3,1,0,0,0,8,6,9,0,5,2] [10] [] t114230 = true := by
  decide +kernel
def t114229 : CertTree := (.conflictDup 4 6 8 11)
theorem t114229_ok : checkTreeNode 12 85 11 [3,1,0,0,9,8,6,0,10,5,2] [] [] t114229 = true := by
  decide +kernel
def t114228 : CertTree := (.branch false t153983 [(2,t153984),(3,t153985),(8,t153986)])
theorem t114228_ok : checkTreeNode 12 85 11 [3,1,0,0,9,8,6,10,0,5,2] [] [] t114228 = true := by
  dsimp only [t114228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153983_ok,t153984_ok,t153985_ok,t153986_ok]
  decide +kernel
def t114227 : CertTree := (.branch false t153979 [(2,t153980),(7,t153981),(8,t153982)])
theorem t114227_ok : checkTreeNode 12 85 11 [3,1,0,10,9,8,6,0,0,5,2] [] [] t114227 = true := by
  dsimp only [t114227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153979_ok,t153980_ok,t153981_ok,t153982_ok]
  decide +kernel
def t114226 : CertTree := (.conflictDup 0 3 5 7)
theorem t114226_ok : checkTreeNode 12 85 11 [3,1,10,0,9,8,6,0,0,5,2] [] [] t114226 = true := by
  decide +kernel
def t114225 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t114225_ok : checkTreeNode 12 85 11 [3,1,0,0,9,8,6,0,0,5,2] [10] [] t114225 = true := by
  decide +kernel
def t114224 : CertTree := (.branch false t153975 [(2,t153976),(4,t153977),(7,t153978)])
theorem t114224_ok : checkTreeNode 12 85 11 [3,1,0,9,0,8,6,0,10,5,2] [] [] t114224 = true := by
  dsimp only [t114224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153975_ok,t153976_ok,t153977_ok,t153978_ok]
  decide +kernel
def t114223 : CertTree := (.branch false t153971 [(2,t153972),(4,t153973),(8,t153974)])
theorem t114223_ok : checkTreeNode 12 85 11 [3,1,0,9,0,8,6,10,0,5,2] [] [] t114223 = true := by
  dsimp only [t114223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153971_ok,t153972_ok,t153973_ok,t153974_ok]
  decide +kernel
def t114222 : CertTree := (.branch false t153967 [(2,t153968),(7,t153969),(8,t153970)])
theorem t114222_ok : checkTreeNode 12 85 11 [3,1,0,9,10,8,6,0,0,5,2] [] [] t114222 = true := by
  dsimp only [t114222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153967_ok,t153968_ok,t153969_ok,t153970_ok]
  decide +kernel
def t114221 : CertTree := (.conflictDup 0 3 5 7)
theorem t114221_ok : checkTreeNode 12 85 11 [3,1,10,9,0,8,6,0,0,5,2] [] [] t114221 = true := by
  decide +kernel
def t114220 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114220_ok : checkTreeNode 12 85 11 [3,1,0,9,0,8,6,0,0,5,2] [10] [] t114220 = true := by
  decide +kernel
def t114219 : CertTree := (.conflictDup 6 8 8 11)
theorem t114219_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,6,10,9,5,2] [] [] t114219 = true := by
  decide +kernel
def t114218 : CertTree := (.conflictDup 5 7 8 11)
theorem t114218_ok : checkTreeNode 12 85 11 [3,1,0,0,8,10,6,0,9,5,2] [] [] t114218 = true := by
  decide +kernel
def t114217 : CertTree := (.branch false t153963 [(2,t153964),(5,t153965),(7,t153966)])
theorem t114217_ok : checkTreeNode 12 85 11 [3,1,0,10,8,0,6,0,9,5,2] [] [] t114217 = true := by
  dsimp only [t114217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153963_ok,t153964_ok,t153965_ok,t153966_ok]
  decide +kernel
def t114216 : CertTree := (.conflictDup 0 3 8 10)
theorem t114216_ok : checkTreeNode 12 85 11 [3,1,10,0,8,0,6,0,9,5,2] [] [] t114216 = true := by
  decide +kernel
def t114215 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t114215_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,6,0,9,5,2] [10] [] t114215 = true := by
  decide +kernel
def t114214 : CertTree := (.conflictDup 6 8 8 10)
theorem t114214_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,6,9,10,5,2] [] [] t114214 = true := by
  decide +kernel
def t114213 : CertTree := (.branch false t153959 [(2,t153960),(3,t153961),(8,t153962)])
theorem t114213_ok : checkTreeNode 12 85 11 [3,1,0,0,8,10,6,9,0,5,2] [] [] t114213 = true := by
  dsimp only [t114213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153959_ok,t153960_ok,t153961_ok,t153962_ok]
  decide +kernel
def t114212 : CertTree := (.branch false t153955 [(2,t153956),(5,t153957),(8,t153958)])
theorem t114212_ok : checkTreeNode 12 85 11 [3,1,0,10,8,0,6,9,0,5,2] [] [] t114212 = true := by
  dsimp only [t114212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153955_ok,t153956_ok,t153957_ok,t153958_ok]
  decide +kernel
def t114211 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t114211_ok : checkTreeNode 12 85 11 [3,1,10,0,8,0,6,9,0,5,2] [] [] t114211 = true := by
  decide +kernel
def t114210 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t114210_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,6,9,0,5,2] [10] [] t114210 = true := by
  decide +kernel
def t114209 : CertTree := (.conflictDup 4 6 8 11)
theorem t114209_ok : checkTreeNode 12 85 11 [3,1,0,0,8,9,6,0,10,5,2] [] [] t114209 = true := by
  decide +kernel
def t114208 : CertTree := (.branch false t153951 [(2,t153952),(3,t153953),(8,t153954)])
theorem t114208_ok : checkTreeNode 12 85 11 [3,1,0,0,8,9,6,10,0,5,2] [] [] t114208 = true := by
  dsimp only [t114208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153951_ok,t153952_ok,t153953_ok,t153954_ok]
  decide +kernel
def t114207 : CertTree := (.branch false t153947 [(2,t153948),(7,t153949),(8,t153950)])
theorem t114207_ok : checkTreeNode 12 85 11 [3,1,0,10,8,9,6,0,0,5,2] [] [] t114207 = true := by
  dsimp only [t114207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153947_ok,t153948_ok,t153949_ok,t153950_ok]
  decide +kernel
def t114206 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t114206_ok : checkTreeNode 12 85 11 [3,1,10,0,8,9,6,0,0,5,2] [] [] t114206 = true := by
  decide +kernel
def t114205 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t114205_ok : checkTreeNode 12 85 11 [3,1,0,0,8,9,6,0,0,5,2] [10] [] t114205 = true := by
  decide +kernel
def t114204 : CertTree := (.conflictDup 3 5 8 11)
theorem t114204_ok : checkTreeNode 12 85 11 [3,1,0,9,8,0,6,0,10,5,2] [] [] t114204 = true := by
  decide +kernel
def t114203 : CertTree := (.branch false t153943 [(2,t153944),(5,t153945),(8,t153946)])
theorem t114203_ok : checkTreeNode 12 85 11 [3,1,0,9,8,0,6,10,0,5,2] [] [] t114203 = true := by
  dsimp only [t114203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153943_ok,t153944_ok,t153945_ok,t153946_ok]
  decide +kernel
def t114202 : CertTree := (.branch false t153939 [(2,t153940),(7,t153941),(8,t153942)])
theorem t114202_ok : checkTreeNode 12 85 11 [3,1,0,9,8,10,6,0,0,5,2] [] [] t114202 = true := by
  dsimp only [t114202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153939_ok,t153940_ok,t153941_ok,t153942_ok]
  decide +kernel
def t114201 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t114201_ok : checkTreeNode 12 85 11 [3,1,10,9,8,0,6,0,0,5,2] [] [] t114201 = true := by
  decide +kernel
def t114200 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t114200_ok : checkTreeNode 12 85 11 [3,1,0,9,8,0,6,0,0,5,2] [10] [] t114200 = true := by
  decide +kernel
def t114199 : CertTree := (.conflictDup 6 8 8 11)
theorem t114199_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,6,10,9,5,2] [] [] t114199 = true := by
  decide +kernel
def t114198 : CertTree := (.conflictDup 5 7 8 11)
theorem t114198_ok : checkTreeNode 12 85 11 [3,1,0,8,0,10,6,0,9,5,2] [] [] t114198 = true := by
  decide +kernel
def t114197 : CertTree := (.branch false t153935 [(2,t153936),(5,t153937),(7,t153938)])
theorem t114197_ok : checkTreeNode 12 85 11 [3,1,0,8,10,0,6,0,9,5,2] [] [] t114197 = true := by
  dsimp only [t114197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153935_ok,t153936_ok,t153937_ok,t153938_ok]
  decide +kernel
def t114196 : CertTree := (.conflictDup 0 3 8 10)
theorem t114196_ok : checkTreeNode 12 85 11 [3,1,10,8,0,0,6,0,9,5,2] [] [] t114196 = true := by
  decide +kernel
def t114195 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t114195_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,6,0,9,5,2] [10] [] t114195 = true := by
  decide +kernel
def t114194 : CertTree := (.conflictDup 6 8 8 10)
theorem t114194_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,6,9,10,5,2] [] [] t114194 = true := by
  decide +kernel
def t114193 : CertTree := (.branch false t153931 [(2,t153932),(4,t153933),(8,t153934)])
theorem t114193_ok : checkTreeNode 12 85 11 [3,1,0,8,0,10,6,9,0,5,2] [] [] t114193 = true := by
  dsimp only [t114193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153931_ok,t153932_ok,t153933_ok,t153934_ok]
  decide +kernel
def t114192 : CertTree := (.branch false t153927 [(2,t153928),(5,t153929),(8,t153930)])
theorem t114192_ok : checkTreeNode 12 85 11 [3,1,0,8,10,0,6,9,0,5,2] [] [] t114192 = true := by
  dsimp only [t114192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153927_ok,t153928_ok,t153929_ok,t153930_ok]
  decide +kernel
def t114191 : CertTree := (.dual 4 [(1,p 0x5c94a07962948),(2,p 0x1a294a)] [])
theorem t114191_ok : checkTreeNode 12 85 11 [3,1,10,8,0,0,6,9,0,5,2] [] [] t114191 = true := by
  decide +kernel
def t114190 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t114190_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,6,9,0,5,2] [10] [] t114190 = true := by
  decide +kernel
def t114189 : CertTree := (.conflictDup 5 7 8 10)
theorem t114189_ok : checkTreeNode 12 85 11 [3,1,0,8,0,9,6,0,10,5,2] [] [] t114189 = true := by
  decide +kernel
def t114188 : CertTree := (.branch false t153923 [(2,t153924),(4,t153925),(8,t153926)])
theorem t114188_ok : checkTreeNode 12 85 11 [3,1,0,8,0,9,6,10,0,5,2] [] [] t114188 = true := by
  dsimp only [t114188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153923_ok,t153924_ok,t153925_ok,t153926_ok]
  decide +kernel
def t114187 : CertTree := (.branch false t153919 [(2,t153920),(7,t153921),(8,t153922)])
theorem t114187_ok : checkTreeNode 12 85 11 [3,1,0,8,10,9,6,0,0,5,2] [] [] t114187 = true := by
  dsimp only [t114187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153919_ok,t153920_ok,t153921_ok,t153922_ok]
  decide +kernel
def t114186 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t114186_ok : checkTreeNode 12 85 11 [3,1,10,8,0,9,6,0,0,5,2] [] [] t114186 = true := by
  decide +kernel
def t114185 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114185_ok : checkTreeNode 12 85 11 [3,1,0,8,0,9,6,0,0,5,2] [10] [] t114185 = true := by
  decide +kernel
def t114184 : CertTree := (.conflictDup 3 5 8 11)
theorem t114184_ok : checkTreeNode 12 85 11 [3,1,0,8,9,0,6,0,10,5,2] [] [] t114184 = true := by
  decide +kernel
def t114183 : CertTree := (.branch false t153915 [(2,t153916),(5,t153917),(8,t153918)])
theorem t114183_ok : checkTreeNode 12 85 11 [3,1,0,8,9,0,6,10,0,5,2] [] [] t114183 = true := by
  dsimp only [t114183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153915_ok,t153916_ok,t153917_ok,t153918_ok]
  decide +kernel
def t114182 : CertTree := (.branch false t153911 [(2,t153912),(7,t153913),(8,t153914)])
theorem t114182_ok : checkTreeNode 12 85 11 [3,1,0,8,9,10,6,0,0,5,2] [] [] t114182 = true := by
  dsimp only [t114182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153911_ok,t153912_ok,t153913_ok,t153914_ok]
  decide +kernel
def t114181 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t114181_ok : checkTreeNode 12 85 11 [3,1,10,8,9,0,6,0,0,5,2] [] [] t114181 = true := by
  decide +kernel
def t114180 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t114180_ok : checkTreeNode 12 85 11 [3,1,0,8,9,0,6,0,0,5,2] [10] [] t114180 = true := by
  decide +kernel
def t75157 : CertTree := (.conflictDup 6 8 8 10)
theorem t75157_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,6,8,9,5,2] [] [] t75157 = true := by
  decide +kernel
def t75156 : CertTree := (.branch false t114245 [(2,t114246),(3,t114247),(4,t114248),(8,t114249)])
theorem t75156_ok : checkTreeNode 12 85 10 [3,1,0,0,0,9,6,8,0,5,2] [] [] t75156 = true := by
  dsimp only [t75156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114245_ok,t114246_ok,t114247_ok,t114248_ok,t114249_ok]
  decide +kernel
def t75155 : CertTree := (.branch false t114240 [(2,t114241),(3,t114242),(5,t114243),(8,t114244)])
theorem t75155_ok : checkTreeNode 12 85 10 [3,1,0,0,9,0,6,8,0,5,2] [] [] t75155 = true := by
  dsimp only [t75155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114240_ok,t114241_ok,t114242_ok,t114243_ok,t114244_ok]
  decide +kernel
def t75154 : CertTree := (.branch false t114235 [(2,t114236),(4,t114237),(5,t114238),(8,t114239)])
theorem t75154_ok : checkTreeNode 12 85 10 [3,1,0,9,0,0,6,8,0,5,2] [] [] t75154 = true := by
  dsimp only [t75154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114235_ok,t114236_ok,t114237_ok,t114238_ok,t114239_ok]
  decide +kernel
def t75153 : CertTree := (.dual 2 [(1,p 0xa4a46962108),(1,p 0x6962108)] [])
theorem t75153_ok : checkTreeNode 12 85 10 [3,1,9,0,0,0,6,8,0,5,2] [] [] t75153 = true := by
  decide +kernel
def t75152 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t75152_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,6,8,0,5,2] [9] [] t75152 = true := by
  decide +kernel
def t75151 : CertTree := (.conflictDup 5 7 8 10)
theorem t75151_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,6,0,9,5,2] [] [] t75151 = true := by
  decide +kernel
def t75150 : CertTree := (.branch false t114230 [(2,t114231),(3,t114232),(4,t114233),(8,t114234)])
theorem t75150_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,6,9,0,5,2] [] [] t75150 = true := by
  dsimp only [t75150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114230_ok,t114231_ok,t114232_ok,t114233_ok,t114234_ok]
  decide +kernel
def t75149 : CertTree := (.branch false t114225 [(2,t114226),(3,t114227),(7,t114228),(8,t114229)])
theorem t75149_ok : checkTreeNode 12 85 10 [3,1,0,0,9,8,6,0,0,5,2] [] [] t75149 = true := by
  dsimp only [t75149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114225_ok,t114226_ok,t114227_ok,t114228_ok,t114229_ok]
  decide +kernel
def t75148 : CertTree := (.branch false t114220 [(2,t114221),(4,t114222),(7,t114223),(8,t114224)])
theorem t75148_ok : checkTreeNode 12 85 10 [3,1,0,9,0,8,6,0,0,5,2] [] [] t75148 = true := by
  dsimp only [t75148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114220_ok,t114221_ok,t114222_ok,t114223_ok,t114224_ok]
  decide +kernel
def t75147 : CertTree := (.dual 2 [(1,p 0x152108162108),(1,p 0x2108162108)] [])
theorem t75147_ok : checkTreeNode 12 85 10 [3,1,9,0,0,8,6,0,0,5,2] [] [] t75147 = true := by
  decide +kernel
def t75146 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t75146_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,6,0,0,5,2] [9] [] t75146 = true := by
  decide +kernel
def t75145 : CertTree := (.branch false t114215 [(2,t114216),(3,t114217),(5,t114218),(7,t114219)])
theorem t75145_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,6,0,9,5,2] [] [] t75145 = true := by
  dsimp only [t75145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114215_ok,t114216_ok,t114217_ok,t114218_ok,t114219_ok]
  decide +kernel
def t75144 : CertTree := (.branch false t114210 [(2,t114211),(3,t114212),(5,t114213),(8,t114214)])
theorem t75144_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,6,9,0,5,2] [] [] t75144 = true := by
  dsimp only [t75144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114210_ok,t114211_ok,t114212_ok,t114213_ok,t114214_ok]
  decide +kernel
def t75143 : CertTree := (.branch false t114205 [(2,t114206),(3,t114207),(7,t114208),(8,t114209)])
theorem t75143_ok : checkTreeNode 12 85 10 [3,1,0,0,8,9,6,0,0,5,2] [] [] t75143 = true := by
  dsimp only [t75143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114205_ok,t114206_ok,t114207_ok,t114208_ok,t114209_ok]
  decide +kernel
def t75142 : CertTree := (.branch false t114200 [(2,t114201),(5,t114202),(7,t114203),(8,t114204)])
theorem t75142_ok : checkTreeNode 12 85 10 [3,1,0,9,8,0,6,0,0,5,2] [] [] t75142 = true := by
  dsimp only [t75142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114200_ok,t114201_ok,t114202_ok,t114203_ok,t114204_ok]
  decide +kernel
def t75141 : CertTree := (.dual 1 [(1,p 0x99084063182108)] [])
theorem t75141_ok : checkTreeNode 12 85 10 [3,1,9,0,8,0,6,0,0,5,2] [] [] t75141 = true := by
  decide +kernel
def t75140 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t75140_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,6,0,0,5,2] [9] [] t75140 = true := by
  decide +kernel
def t75139 : CertTree := (.branch false t114195 [(2,t114196),(4,t114197),(5,t114198),(7,t114199)])
theorem t75139_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,6,0,9,5,2] [] [] t75139 = true := by
  dsimp only [t75139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114195_ok,t114196_ok,t114197_ok,t114198_ok,t114199_ok]
  decide +kernel
def t75138 : CertTree := (.branch false t114190 [(2,t114191),(4,t114192),(5,t114193),(8,t114194)])
theorem t75138_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,6,9,0,5,2] [] [] t75138 = true := by
  dsimp only [t75138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114190_ok,t114191_ok,t114192_ok,t114193_ok,t114194_ok]
  decide +kernel
def t75137 : CertTree := (.branch false t114185 [(2,t114186),(4,t114187),(7,t114188),(8,t114189)])
theorem t75137_ok : checkTreeNode 12 85 10 [3,1,0,8,0,9,6,0,0,5,2] [] [] t75137 = true := by
  dsimp only [t75137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114185_ok,t114186_ok,t114187_ok,t114188_ok,t114189_ok]
  decide +kernel
def t75136 : CertTree := (.branch false t114180 [(2,t114181),(5,t114182),(7,t114183),(8,t114184)])
theorem t75136_ok : checkTreeNode 12 85 10 [3,1,0,8,9,0,6,0,0,5,2] [] [] t75136 = true := by
  dsimp only [t75136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114180_ok,t114181_ok,t114182_ok,t114183_ok,t114184_ok]
  decide +kernel
def t75135 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t75135_ok : checkTreeNode 12 85 10 [3,1,9,8,0,0,6,0,0,5,2] [] [] t75135 = true := by
  decide +kernel
def t75134 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t75134_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,6,0,0,5,2] [9] [] t75134 = true := by
  decide +kernel
def t40403 : CertTree := (.branch false t75152 [(2,t75153),(3,t75154),(4,t75155),(5,t75156),(8,t75157)])
theorem t40403_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,6,8,0,5,2] [] [] t40403 = true := by
  dsimp only [t40403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75152_ok,t75153_ok,t75154_ok,t75155_ok,t75156_ok,t75157_ok]
  decide +kernel
def t40402 : CertTree := (.branch false t75146 [(2,t75147),(3,t75148),(4,t75149),(7,t75150),(8,t75151)])
theorem t40402_ok : checkTreeNode 12 85 9 [3,1,0,0,0,8,6,0,0,5,2] [] [] t40402 = true := by
  dsimp only [t40402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75146_ok,t75147_ok,t75148_ok,t75149_ok,t75150_ok,t75151_ok]
  decide +kernel
def t40401 : CertTree := (.branch false t75140 [(2,t75141),(3,t75142),(5,t75143),(7,t75144),(8,t75145)])
theorem t40401_ok : checkTreeNode 12 85 9 [3,1,0,0,8,0,6,0,0,5,2] [] [] t40401 = true := by
  dsimp only [t40401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75140_ok,t75141_ok,t75142_ok,t75143_ok,t75144_ok,t75145_ok]
  decide +kernel
def t40400 : CertTree := (.branch false t75134 [(2,t75135),(4,t75136),(5,t75137),(7,t75138),(8,t75139)])
theorem t40400_ok : checkTreeNode 12 85 9 [3,1,0,8,0,0,6,0,0,5,2] [] [] t40400 = true := by
  dsimp only [t40400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75134_ok,t75135_ok,t75136_ok,t75137_ok,t75138_ok,t75139_ok]
  decide +kernel
end Pure12L85
