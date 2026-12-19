import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208159 : CertTree := (.conflictDup 4 7 7 9)
theorem t208159_ok : checkTreeNode 12 85 16 [1,2,0,9,10,4,8,15,7,6,5] [] [] t208159 = true := by
  decide +kernel
def t208158 : CertTree := (.conflictDup 0 3 8 11)
theorem t208158_ok : checkTreeNode 12 85 16 [1,2,15,9,10,4,8,0,7,6,5] [] [] t208158 = true := by
  decide +kernel
def t208157 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208157_ok : checkTreeNode 12 85 16 [1,2,0,9,10,4,8,0,7,6,5] [15] [] t208157 = true := by
  decide +kernel
def t208156 : CertTree := (.conflictDup 4 7 7 9)
theorem t208156_ok : checkTreeNode 12 85 16 [1,2,0,9,8,4,10,15,7,6,5] [] [] t208156 = true := by
  decide +kernel
def t208155 : CertTree := (.conflictDup 0 3 8 11)
theorem t208155_ok : checkTreeNode 12 85 16 [1,2,15,9,8,4,10,0,7,6,5] [] [] t208155 = true := by
  decide +kernel
def t208154 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208154_ok : checkTreeNode 12 85 16 [1,2,0,9,8,4,10,0,7,6,5] [15] [] t208154 = true := by
  decide +kernel
def t201645 : CertTree := (.branch false t208157 [(2,t208158),(7,t208159)])
theorem t201645_ok : checkTreeNode 12 85 15 [1,2,0,9,10,4,8,0,7,6,5] [] [] t201645 = true := by
  dsimp only [t201645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208157_ok,t208158_ok,t208159_ok]
  decide +kernel
def t201644 : CertTree := (.branch false t208154 [(2,t208155),(7,t208156)])
theorem t201644_ok : checkTreeNode 12 85 15 [1,2,0,9,8,4,10,0,7,6,5] [] [] t201644 = true := by
  dsimp only [t201644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208154_ok,t208155_ok,t208156_ok]
  decide +kernel
def t186608 : CertTree := (.advance 4 6 t201645)
theorem t186608_ok : checkTreeNode 12 85 14 [1,2,0,9,10,4,8,0,7,6,5] [] [] t186608 = true := by
  dsimp only [t186608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201645_ok]
  decide +kernel
def t186607 : CertTree := (.advance 5 7 t201644)
theorem t186607_ok : checkTreeNode 12 85 14 [1,2,0,9,8,4,10,0,7,6,5] [] [] t186607 = true := by
  dsimp only [t186607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201644_ok]
  decide +kernel
def t186606 : CertTree := (.conflictDup 4 7 7 9)
theorem t186606_ok : checkTreeNode 12 85 14 [1,2,0,7,10,4,8,13,9,6,5] [] [] t186606 = true := by
  decide +kernel
def t186605 : CertTree := (.conflictDup 2 4 8 11)
theorem t186605_ok : checkTreeNode 12 85 14 [1,2,13,7,10,4,8,0,9,6,5] [] [] t186605 = true := by
  decide +kernel
def t186604 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186604_ok : checkTreeNode 12 85 14 [1,2,0,7,10,4,8,0,9,6,5] [13] [] t186604 = true := by
  decide +kernel
def t157782 : CertTree := (.conflictDup 4 7 7 11)
theorem t157782_ok : checkTreeNode 12 85 13 [1,2,0,9,10,4,12,8,7,6,5] [] [] t157782 = true := by
  decide +kernel
def t157781 : CertTree := (.conflictDup 2 4 7 10)
theorem t157781_ok : checkTreeNode 12 85 13 [1,2,12,9,10,4,0,8,7,6,5] [] [] t157781 = true := by
  decide +kernel
def t157780 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157780_ok : checkTreeNode 12 85 13 [1,2,0,9,10,4,0,8,7,6,5] [12] [] t157780 = true := by
  decide +kernel
def t157779 : CertTree := (.advance 8 10 t186608)
theorem t157779_ok : checkTreeNode 12 85 13 [1,2,0,9,10,4,8,0,7,6,5] [] [] t157779 = true := by
  dsimp only [t157779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186608_ok]
  decide +kernel
def t157778 : CertTree := (.advance 8 10 t186607)
theorem t157778_ok : checkTreeNode 12 85 13 [1,2,0,9,8,4,10,0,7,6,5] [] [] t157778 = true := by
  dsimp only [t157778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186607_ok]
  decide +kernel
def t157777 : CertTree := (.conflictDup 4 7 8 11)
theorem t157777_ok : checkTreeNode 12 85 13 [1,2,0,8,10,4,9,7,12,6,5] [] [] t157777 = true := by
  decide +kernel
def t157776 : CertTree := (.conflictDup 2 4 5 8)
theorem t157776_ok : checkTreeNode 12 85 13 [1,2,12,8,10,4,9,7,0,6,5] [] [] t157776 = true := by
  decide +kernel
def t157775 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157775_ok : checkTreeNode 12 85 13 [1,2,0,8,10,4,9,7,0,6,5] [12] [] t157775 = true := by
  decide +kernel
def t157774 : CertTree := (.conflictDup 3 5 5 7)
theorem t157774_ok : checkTreeNode 12 85 13 [1,2,0,7,9,4,12,10,8,6,5] [] [] t157774 = true := by
  decide +kernel
def t157773 : CertTree := (.conflictDup 2 4 8 11)
theorem t157773_ok : checkTreeNode 12 85 13 [1,2,12,7,9,4,0,10,8,6,5] [] [] t157773 = true := by
  decide +kernel
def t157772 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157772_ok : checkTreeNode 12 85 13 [1,2,0,7,9,4,0,10,8,6,5] [12] [] t157772 = true := by
  decide +kernel
def t157771 : CertTree := (.branch false t186604 [(2,t186605),(7,t186606)])
theorem t157771_ok : checkTreeNode 12 85 13 [1,2,0,7,10,4,8,0,9,6,5] [] [] t157771 = true := by
  dsimp only [t157771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186604_ok,t186605_ok,t186606_ok]
  decide +kernel
def t117929 : CertTree := (.conflictDup 6 8 8 10)
theorem t117929_ok : checkTreeNode 12 85 12 [1,2,0,6,10,9,4,11,8,7,5] [] [] t117929 = true := by
  decide +kernel
def t117928 : CertTree := (.conflictDup 0 4 8 11)
theorem t117928_ok : checkTreeNode 12 85 12 [1,2,11,6,10,9,4,0,8,7,5] [] [] t117928 = true := by
  decide +kernel
def t117927 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t117927_ok : checkTreeNode 12 85 12 [1,2,0,6,10,9,4,0,8,7,5] [11] [] t117927 = true := by
  decide +kernel
def t117912 : CertTree := (.branch false t157780 [(2,t157781),(6,t157782)])
theorem t117912_ok : checkTreeNode 12 85 12 [1,2,0,9,10,4,0,8,7,6,5] [] [] t117912 = true := by
  dsimp only [t117912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157780_ok,t157781_ok,t157782_ok]
  decide +kernel
def t117911 : CertTree := (.advance 5 7 t157779)
theorem t117911_ok : checkTreeNode 12 85 12 [1,2,0,9,10,4,8,0,7,6,5] [] [] t117911 = true := by
  dsimp only [t117911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157779_ok]
  decide +kernel
def t117910 : CertTree := (.advance 4 6 t157778)
theorem t117910_ok : checkTreeNode 12 85 12 [1,2,0,9,8,4,10,0,7,6,5] [] [] t117910 = true := by
  dsimp only [t117910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157778_ok]
  decide +kernel
def t117909 : CertTree := (.branch false t157775 [(2,t157776),(8,t157777)])
theorem t117909_ok : checkTreeNode 12 85 12 [1,2,0,8,10,4,9,7,0,6,5] [] [] t117909 = true := by
  dsimp only [t117909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157775_ok,t157776_ok,t157777_ok]
  decide +kernel
def t117908 : CertTree := (.branch false t157772 [(2,t157773),(6,t157774)])
theorem t117908_ok : checkTreeNode 12 85 12 [1,2,0,7,9,4,0,10,8,6,5] [] [] t117908 = true := by
  dsimp only [t117908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157772_ok,t157773_ok,t157774_ok]
  decide +kernel
def t117907 : CertTree := (.advance 5 7 t157771)
theorem t117907_ok : checkTreeNode 12 85 12 [1,2,0,7,10,4,8,0,9,6,5] [] [] t117907 = true := by
  dsimp only [t117907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157771_ok]
  decide +kernel
def t80000 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t80000_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,4,10,8,7,5] [] [] t80000 = true := by
  decide +kernel
def t79999 : CertTree := (.branch false t117927 [(2,t117928),(7,t117929)])
theorem t79999_ok : checkTreeNode 12 85 11 [1,2,0,6,10,9,4,0,8,7,5] [] [] t79999 = true := by
  dsimp only [t79999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117927_ok,t117928_ok,t117929_ok]
  decide +kernel
def t79998 : CertTree := (.conflictDup 1 3 9 11)
theorem t79998_ok : checkTreeNode 12 85 11 [1,2,10,6,0,9,4,0,8,7,5] [] [] t79998 = true := by
  decide +kernel
def t79997 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79997_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,4,0,8,7,5] [10] [] t79997 = true := by
  decide +kernel
def t79996 : CertTree := (.conflictDup 3 5 6 8)
theorem t79996_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,4,10,9,7,5] [] [] t79996 = true := by
  decide +kernel
def t79995 : CertTree := (.conflictDup 3 5 5 7)
theorem t79995_ok : checkTreeNode 12 85 11 [1,2,0,6,8,10,4,0,9,7,5] [] [] t79995 = true := by
  decide +kernel
def t79994 : CertTree := (.conflictDup 1 3 9 11)
theorem t79994_ok : checkTreeNode 12 85 11 [1,2,10,6,8,0,4,0,9,7,5] [] [] t79994 = true := by
  decide +kernel
def t79993 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79993_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,4,0,9,7,5] [10] [] t79993 = true := by
  decide +kernel
def t79992 : CertTree := (.conflictDup 4 6 8 10)
theorem t79992_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,4,0,10,7,5] [] [] t79992 = true := by
  decide +kernel
def t79991 : CertTree := (.conflictDup 3 5 6 8)
theorem t79991_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,4,10,0,7,5] [] [] t79991 = true := by
  decide +kernel
def t79990 : CertTree := (.conflictDup 1 3 9 11)
theorem t79990_ok : checkTreeNode 12 85 11 [1,2,10,6,8,9,4,0,0,7,5] [] [] t79990 = true := by
  decide +kernel
def t79989 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79989_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,4,0,0,7,5] [10] [] t79989 = true := by
  decide +kernel
def t79988 : CertTree := (.conflictDup 6 8 9 11)
theorem t79988_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,4,10,7,9,5] [] [] t79988 = true := by
  decide +kernel
def t79987 : CertTree := (.conflictDup 3 5 8 10)
theorem t79987_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,4,0,7,9,5] [] [] t79987 = true := by
  decide +kernel
def t79986 : CertTree := (.conflictDup 2 4 8 10)
theorem t79986_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,4,0,7,9,5] [] [] t79986 = true := by
  decide +kernel
def t79985 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79985_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,4,0,7,9,5] [10] [] t79985 = true := by
  decide +kernel
def t79984 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t79984_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,4,10,9,8,5] [] [] t79984 = true := by
  decide +kernel
def t79983 : CertTree := (.conflictDup 4 6 8 10)
theorem t79983_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,4,0,9,8,5] [] [] t79983 = true := by
  decide +kernel
def t79982 : CertTree := (.conflictDup 0 3 9 11)
theorem t79982_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,4,0,9,8,5] [] [] t79982 = true := by
  decide +kernel
def t79981 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79981_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,4,0,9,8,5] [10] [] t79981 = true := by
  decide +kernel
def t79849 : CertTree := (.conflictDup 6 8 8 11)
theorem t79849_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,10,8,7,6,5] [] [] t79849 = true := by
  decide +kernel
def t79848 : CertTree := (.advance 9 11 t117912)
theorem t79848_ok : checkTreeNode 12 85 11 [1,2,0,9,10,4,0,8,7,6,5] [] [] t79848 = true := by
  dsimp only [t79848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117912_ok]
  decide +kernel
def t79847 : CertTree := (.conflictDup 0 3 8 10)
theorem t79847_ok : checkTreeNode 12 85 11 [1,2,10,9,0,4,0,8,7,6,5] [] [] t79847 = true := by
  decide +kernel
def t79846 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79846_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,0,8,7,6,5] [10] [] t79846 = true := by
  decide +kernel
def t79845 : CertTree := (.conflictDup 6 8 8 11)
theorem t79845_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,8,10,7,6,5] [] [] t79845 = true := by
  decide +kernel
def t79844 : CertTree := (.advance 9 11 t117911)
theorem t79844_ok : checkTreeNode 12 85 11 [1,2,0,9,10,4,8,0,7,6,5] [] [] t79844 = true := by
  dsimp only [t79844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117911_ok]
  decide +kernel
def t79843 : CertTree := (.conflictDup 0 3 8 10)
theorem t79843_ok : checkTreeNode 12 85 11 [1,2,10,9,0,4,8,0,7,6,5] [] [] t79843 = true := by
  decide +kernel
def t79842 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79842_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,8,0,7,6,5] [10] [] t79842 = true := by
  decide +kernel
def t79841 : CertTree := (.conflictDup 4 7 7 10)
theorem t79841_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,10,9,7,6,5] [] [] t79841 = true := by
  decide +kernel
def t79840 : CertTree := (.conflictDup 3 5 8 11)
theorem t79840_ok : checkTreeNode 12 85 11 [1,2,0,10,8,4,0,9,7,6,5] [] [] t79840 = true := by
  decide +kernel
def t79839 : CertTree := (.conflictDup 0 3 8 10)
theorem t79839_ok : checkTreeNode 12 85 11 [1,2,10,0,8,4,0,9,7,6,5] [] [] t79839 = true := by
  decide +kernel
def t79838 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79838_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,0,9,7,6,5] [10] [] t79838 = true := by
  decide +kernel
def t79837 : CertTree := (.conflictDup 3 5 7 9)
theorem t79837_ok : checkTreeNode 12 85 11 [1,2,0,9,8,4,0,10,7,6,5] [] [] t79837 = true := by
  decide +kernel
def t79836 : CertTree := (.advance 9 11 t117910)
theorem t79836_ok : checkTreeNode 12 85 11 [1,2,0,9,8,4,10,0,7,6,5] [] [] t79836 = true := by
  dsimp only [t79836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117910_ok]
  decide +kernel
def t79835 : CertTree := (.conflictDup 0 3 8 10)
theorem t79835_ok : checkTreeNode 12 85 11 [1,2,10,9,8,4,0,0,7,6,5] [] [] t79835 = true := by
  decide +kernel
def t79834 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t79834_ok : checkTreeNode 12 85 11 [1,2,0,9,8,4,0,0,7,6,5] [10] [] t79834 = true := by
  decide +kernel
def t79833 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79833_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,10,9,7,6,5] [] [] t79833 = true := by
  decide +kernel
def t79832 : CertTree := (.conflictDup 3 5 8 11)
theorem t79832_ok : checkTreeNode 12 85 11 [1,2,0,8,10,4,0,9,7,6,5] [] [] t79832 = true := by
  decide +kernel
def t79831 : CertTree := (.conflictDup 2 4 8 11)
theorem t79831_ok : checkTreeNode 12 85 11 [1,2,10,8,0,4,0,9,7,6,5] [] [] t79831 = true := by
  decide +kernel
def t79830 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79830_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,0,9,7,6,5] [10] [] t79830 = true := by
  decide +kernel
def t79829 : CertTree := (.conflictDup 5 7 8 10)
theorem t79829_ok : checkTreeNode 12 85 11 [1,2,0,0,9,4,10,7,8,6,5] [] [] t79829 = true := by
  decide +kernel
def t79828 : CertTree := (.conflictDup 3 5 8 11)
theorem t79828_ok : checkTreeNode 12 85 11 [1,2,0,10,9,4,0,7,8,6,5] [] [] t79828 = true := by
  decide +kernel
def t79827 : CertTree := (.conflictDup 0 3 4 6)
theorem t79827_ok : checkTreeNode 12 85 11 [1,2,10,0,9,4,0,7,8,6,5] [] [] t79827 = true := by
  decide +kernel
def t79826 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79826_ok : checkTreeNode 12 85 11 [1,2,0,0,9,4,0,7,8,6,5] [10] [] t79826 = true := by
  decide +kernel
def t79825 : CertTree := (.conflictDup 5 7 8 10)
theorem t79825_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,10,7,8,6,5] [] [] t79825 = true := by
  decide +kernel
def t79824 : CertTree := (.conflictDup 3 5 8 11)
theorem t79824_ok : checkTreeNode 12 85 11 [1,2,0,9,10,4,0,7,8,6,5] [] [] t79824 = true := by
  decide +kernel
def t79823 : CertTree := (.conflictDup 2 4 8 11)
theorem t79823_ok : checkTreeNode 12 85 11 [1,2,10,9,0,4,0,7,8,6,5] [] [] t79823 = true := by
  decide +kernel
def t79822 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79822_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,0,7,8,6,5] [10] [] t79822 = true := by
  decide +kernel
def t79821 : CertTree := (.conflictDup 4 7 8 11)
theorem t79821_ok : checkTreeNode 12 85 11 [1,2,0,0,9,4,8,7,10,6,5] [] [] t79821 = true := by
  decide +kernel
def t79820 : CertTree := (.conflictDup 3 5 5 8)
theorem t79820_ok : checkTreeNode 12 85 11 [1,2,0,10,9,4,8,7,0,6,5] [] [] t79820 = true := by
  decide +kernel
def t79819 : CertTree := (.conflictDup 1 3 5 7)
theorem t79819_ok : checkTreeNode 12 85 11 [1,2,10,0,9,4,8,7,0,6,5] [] [] t79819 = true := by
  decide +kernel
def t79818 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t79818_ok : checkTreeNode 12 85 11 [1,2,0,0,9,4,8,7,0,6,5] [10] [] t79818 = true := by
  decide +kernel
def t79817 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79817_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,8,7,10,6,5] [] [] t79817 = true := by
  decide +kernel
def t79816 : CertTree := (.conflictDup 3 5 5 8)
theorem t79816_ok : checkTreeNode 12 85 11 [1,2,0,9,10,4,8,7,0,6,5] [] [] t79816 = true := by
  decide +kernel
def t79815 : CertTree := (.conflictDup 2 4 5 8)
theorem t79815_ok : checkTreeNode 12 85 11 [1,2,10,9,0,4,8,7,0,6,5] [] [] t79815 = true := by
  decide +kernel
def t79814 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79814_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,8,7,0,6,5] [10] [] t79814 = true := by
  decide +kernel
def t79813 : CertTree := (.conflictDup 4 7 7 10)
theorem t79813_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,10,7,9,6,5] [] [] t79813 = true := by
  decide +kernel
def t79812 : CertTree := (.conflictDup 3 6 7 10)
theorem t79812_ok : checkTreeNode 12 85 11 [1,2,0,10,8,4,0,7,9,6,5] [] [] t79812 = true := by
  decide +kernel
def t79811 : CertTree := (.conflictDup 1 3 4 6)
theorem t79811_ok : checkTreeNode 12 85 11 [1,2,10,0,8,4,0,7,9,6,5] [] [] t79811 = true := by
  decide +kernel
def t79810 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79810_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,0,7,9,6,5] [10] [] t79810 = true := by
  decide +kernel
def t79809 : CertTree := (.conflictDup 4 7 8 11)
theorem t79809_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,9,7,10,6,5] [] [] t79809 = true := by
  decide +kernel
def t79808 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79808_ok : checkTreeNode 12 85 11 [1,2,0,10,8,4,9,7,0,6,5] [] [] t79808 = true := by
  decide +kernel
def t79807 : CertTree := (.conflictDup 0 3 5 7)
theorem t79807_ok : checkTreeNode 12 85 11 [1,2,10,0,8,4,9,7,0,6,5] [] [] t79807 = true := by
  decide +kernel
def t79806 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t79806_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,9,7,0,6,5] [10] [] t79806 = true := by
  decide +kernel
def t79805 : CertTree := (.conflictDup 3 6 8 11)
theorem t79805_ok : checkTreeNode 12 85 11 [1,2,0,9,8,4,0,7,10,6,5] [] [] t79805 = true := by
  decide +kernel
def t79804 : CertTree := (.conflictDup 3 5 6 8)
theorem t79804_ok : checkTreeNode 12 85 11 [1,2,0,9,8,4,10,7,0,6,5] [] [] t79804 = true := by
  decide +kernel
def t79803 : CertTree := (.conflictDup 1 3 4 6)
theorem t79803_ok : checkTreeNode 12 85 11 [1,2,10,9,8,4,0,7,0,6,5] [] [] t79803 = true := by
  decide +kernel
def t79802 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79802_ok : checkTreeNode 12 85 11 [1,2,0,9,8,4,0,7,0,6,5] [10] [] t79802 = true := by
  decide +kernel
def t79801 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79801_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,10,7,9,6,5] [] [] t79801 = true := by
  decide +kernel
def t79800 : CertTree := (.conflictDup 3 6 7 10)
theorem t79800_ok : checkTreeNode 12 85 11 [1,2,0,8,10,4,0,7,9,6,5] [] [] t79800 = true := by
  decide +kernel
def t79799 : CertTree := (.conflictDup 1 4 8 11)
theorem t79799_ok : checkTreeNode 12 85 11 [1,2,10,8,0,4,0,7,9,6,5] [] [] t79799 = true := by
  decide +kernel
def t79798 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79798_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,0,7,9,6,5] [10] [] t79798 = true := by
  decide +kernel
def t79797 : CertTree := (.conflictDup 6 8 8 10)
theorem t79797_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,9,7,10,6,5] [] [] t79797 = true := by
  decide +kernel
def t79796 : CertTree := (.advance 9 11 t117909)
theorem t79796_ok : checkTreeNode 12 85 11 [1,2,0,8,10,4,9,7,0,6,5] [] [] t79796 = true := by
  dsimp only [t79796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117909_ok]
  decide +kernel
def t79795 : CertTree := (.conflictDup 1 4 5 8)
theorem t79795_ok : checkTreeNode 12 85 11 [1,2,10,8,0,4,9,7,0,6,5] [] [] t79795 = true := by
  decide +kernel
def t79794 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79794_ok : checkTreeNode 12 85 11 [1,2,0,8,0,4,9,7,0,6,5] [10] [] t79794 = true := by
  decide +kernel
def t79793 : CertTree := (.conflictDup 3 6 8 11)
theorem t79793_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,0,7,10,6,5] [] [] t79793 = true := by
  decide +kernel
def t79792 : CertTree := (.conflictDup 3 5 6 8)
theorem t79792_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,10,7,0,6,5] [] [] t79792 = true := by
  decide +kernel
def t79791 : CertTree := (.conflictDup 0 3 4 6)
theorem t79791_ok : checkTreeNode 12 85 11 [1,2,10,8,9,4,0,7,0,6,5] [] [] t79791 = true := by
  decide +kernel
def t79790 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79790_ok : checkTreeNode 12 85 11 [1,2,0,8,9,4,0,7,0,6,5] [10] [] t79790 = true := by
  decide +kernel
def t79789 : CertTree := (.conflictDup 6 8 8 11)
theorem t79789_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,10,9,8,6,5] [] [] t79789 = true := by
  decide +kernel
def t79788 : CertTree := (.conflictDup 4 6 8 10)
theorem t79788_ok : checkTreeNode 12 85 11 [1,2,0,7,10,4,0,9,8,6,5] [] [] t79788 = true := by
  decide +kernel
def t79787 : CertTree := (.conflictDup 1 4 8 11)
theorem t79787_ok : checkTreeNode 12 85 11 [1,2,10,7,0,4,0,9,8,6,5] [] [] t79787 = true := by
  decide +kernel
def t79786 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79786_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,0,9,8,6,5] [10] [] t79786 = true := by
  decide +kernel
def t79785 : CertTree := (.conflictDup 6 8 8 11)
theorem t79785_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,9,10,8,6,5] [] [] t79785 = true := by
  decide +kernel
def t79784 : CertTree := (.conflictDup 4 6 8 10)
theorem t79784_ok : checkTreeNode 12 85 11 [1,2,0,7,10,4,9,0,8,6,5] [] [] t79784 = true := by
  decide +kernel
def t79783 : CertTree := (.conflictDup 1 4 8 11)
theorem t79783_ok : checkTreeNode 12 85 11 [1,2,10,7,0,4,9,0,8,6,5] [] [] t79783 = true := by
  decide +kernel
def t79782 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79782_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,9,0,8,6,5] [10] [] t79782 = true := by
  decide +kernel
def t79781 : CertTree := (.advance 9 11 t117908)
theorem t79781_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,0,10,8,6,5] [] [] t79781 = true := by
  dsimp only [t79781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117908_ok]
  decide +kernel
def t79780 : CertTree := (.conflictDup 5 7 8 10)
theorem t79780_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,10,0,8,6,5] [] [] t79780 = true := by
  decide +kernel
def t79779 : CertTree := (.conflictDup 1 4 8 11)
theorem t79779_ok : checkTreeNode 12 85 11 [1,2,10,7,9,4,0,0,8,6,5] [] [] t79779 = true := by
  decide +kernel
def t79778 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t79778_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,0,0,8,6,5] [10] [] t79778 = true := by
  decide +kernel
def t79777 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t79777_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,10,8,9,6,5] [] [] t79777 = true := by
  decide +kernel
def t79776 : CertTree := (.conflictDup 3 5 7 9)
theorem t79776_ok : checkTreeNode 12 85 11 [1,2,0,7,10,4,0,8,9,6,5] [] [] t79776 = true := by
  decide +kernel
def t79775 : CertTree := (.conflictDup 0 4 8 11)
theorem t79775_ok : checkTreeNode 12 85 11 [1,2,10,7,0,4,0,8,9,6,5] [] [] t79775 = true := by
  decide +kernel
def t79774 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79774_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,0,8,9,6,5] [10] [] t79774 = true := by
  decide +kernel
def t79773 : CertTree := (.conflictDup 5 8 8 11)
theorem t79773_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,9,8,10,6,5] [] [] t79773 = true := by
  decide +kernel
def t79772 : CertTree := (.conflictDup 3 5 6 8)
theorem t79772_ok : checkTreeNode 12 85 11 [1,2,0,7,10,4,9,8,0,6,5] [] [] t79772 = true := by
  decide +kernel
def t79771 : CertTree := (.conflictDup 2 4 6 8)
theorem t79771_ok : checkTreeNode 12 85 11 [1,2,10,7,0,4,9,8,0,6,5] [] [] t79771 = true := by
  decide +kernel
def t79770 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79770_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,9,8,0,6,5] [10] [] t79770 = true := by
  decide +kernel
def t79769 : CertTree := (.conflictDup 3 5 8 10)
theorem t79769_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,0,8,10,6,5] [] [] t79769 = true := by
  decide +kernel
def t79768 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79768_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,10,8,0,6,5] [] [] t79768 = true := by
  decide +kernel
def t79767 : CertTree := (.conflictDup 0 3 4 6)
theorem t79767_ok : checkTreeNode 12 85 11 [1,2,10,7,9,4,0,8,0,6,5] [] [] t79767 = true := by
  decide +kernel
def t79766 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79766_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,0,8,0,6,5] [10] [] t79766 = true := by
  decide +kernel
def t79765 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t79765_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,8,10,9,6,5] [] [] t79765 = true := by
  decide +kernel
def t79764 : CertTree := (.advance 9 11 t117907)
theorem t79764_ok : checkTreeNode 12 85 11 [1,2,0,7,10,4,8,0,9,6,5] [] [] t79764 = true := by
  dsimp only [t79764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117907_ok]
  decide +kernel
def t79763 : CertTree := (.conflictDup 0 4 8 11)
theorem t79763_ok : checkTreeNode 12 85 11 [1,2,10,7,0,4,8,0,9,6,5] [] [] t79763 = true := by
  decide +kernel
def t79762 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79762_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,8,0,9,6,5] [10] [] t79762 = true := by
  decide +kernel
def t79761 : CertTree := (.conflictDup 5 8 8 11)
theorem t79761_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,8,9,10,6,5] [] [] t79761 = true := by
  decide +kernel
def t79760 : CertTree := (.conflictDup 3 5 6 8)
theorem t79760_ok : checkTreeNode 12 85 11 [1,2,0,7,10,4,8,9,0,6,5] [] [] t79760 = true := by
  decide +kernel
def t79759 : CertTree := (.conflictDup 2 4 6 8)
theorem t79759_ok : checkTreeNode 12 85 11 [1,2,10,7,0,4,8,9,0,6,5] [] [] t79759 = true := by
  decide +kernel
def t79758 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79758_ok : checkTreeNode 12 85 11 [1,2,0,7,0,4,8,9,0,6,5] [10] [] t79758 = true := by
  decide +kernel
def t79757 : CertTree := (.conflictDup 4 7 8 11)
theorem t79757_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,8,0,10,6,5] [] [] t79757 = true := by
  decide +kernel
def t79756 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79756_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,8,10,0,6,5] [] [] t79756 = true := by
  decide +kernel
def t79755 : CertTree := (.conflictDup 1 3 5 7)
theorem t79755_ok : checkTreeNode 12 85 11 [1,2,10,7,9,4,8,0,0,6,5] [] [] t79755 = true := by
  decide +kernel
def t79754 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79754_ok : checkTreeNode 12 85 11 [1,2,0,7,9,4,8,0,0,6,5] [10] [] t79754 = true := by
  decide +kernel
def t79753 : CertTree := (.conflictDup 3 6 7 9)
theorem t79753_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,0,9,10,6,5] [] [] t79753 = true := by
  decide +kernel
def t79752 : CertTree := (.conflictDup 3 6 6 8)
theorem t79752_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,10,9,0,6,5] [] [] t79752 = true := by
  decide +kernel
def t79751 : CertTree := (.conflictDup 1 3 4 6)
theorem t79751_ok : checkTreeNode 12 85 11 [1,2,10,7,8,4,0,9,0,6,5] [] [] t79751 = true := by
  decide +kernel
def t79750 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79750_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,0,9,0,6,5] [10] [] t79750 = true := by
  decide +kernel
def t79749 : CertTree := (.conflictDup 4 7 8 11)
theorem t79749_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,9,0,10,6,5] [] [] t79749 = true := by
  decide +kernel
def t79748 : CertTree := (.conflictDup 3 6 6 8)
theorem t79748_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,9,10,0,6,5] [] [] t79748 = true := by
  decide +kernel
def t79747 : CertTree := (.conflictDup 0 3 5 7)
theorem t79747_ok : checkTreeNode 12 85 11 [1,2,10,7,8,4,9,0,0,6,5] [] [] t79747 = true := by
  decide +kernel
def t79746 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79746_ok : checkTreeNode 12 85 11 [1,2,0,7,8,4,9,0,0,6,5] [10] [] t79746 = true := by
  decide +kernel
def t44106 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t44106_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,4,9,8,7,5] [] [] t44106 = true := by
  decide +kernel
def t44105 : CertTree := (.branch false t79997 [(2,t79998),(4,t79999),(7,t80000)])
theorem t44105_ok : checkTreeNode 12 85 10 [1,2,0,6,0,9,4,0,8,7,5] [] [] t44105 = true := by
  dsimp only [t44105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79997_ok,t79998_ok,t79999_ok,t80000_ok]
  decide +kernel
def t44104 : CertTree := (.conflictDup 3 5 8 10)
theorem t44104_ok : checkTreeNode 12 85 10 [1,2,0,6,9,0,4,0,8,7,5] [] [] t44104 = true := by
  decide +kernel
def t44103 : CertTree := (.conflictDup 0 3 9 11)
theorem t44103_ok : checkTreeNode 12 85 10 [1,2,9,6,0,0,4,0,8,7,5] [] [] t44103 = true := by
  decide +kernel
def t44102 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44102_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,4,0,8,7,5] [9] [] t44102 = true := by
  decide +kernel
def t44101 : CertTree := (.branch false t79993 [(2,t79994),(5,t79995),(7,t79996)])
theorem t44101_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,4,0,9,7,5] [] [] t44101 = true := by
  dsimp only [t44101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79993_ok,t79994_ok,t79995_ok,t79996_ok]
  decide +kernel
def t44100 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44100_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,4,9,0,7,5] [] [] t44100 = true := by
  decide +kernel
def t44099 : CertTree := (.branch false t79989 [(2,t79990),(7,t79991),(8,t79992)])
theorem t44099_ok : checkTreeNode 12 85 10 [1,2,0,6,8,9,4,0,0,7,5] [] [] t44099 = true := by
  dsimp only [t44099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79989_ok,t79990_ok,t79991_ok,t79992_ok]
  decide +kernel
def t44098 : CertTree := (.conflictDup 0 3 9 11)
theorem t44098_ok : checkTreeNode 12 85 10 [1,2,9,6,8,0,4,0,0,7,5] [] [] t44098 = true := by
  decide +kernel
def t44097 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t44097_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,4,0,0,7,5] [9] [] t44097 = true := by
  decide +kernel
def t44096 : CertTree := (.conflictDup 6 8 9 11)
theorem t44096_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,4,9,7,8,5] [] [] t44096 = true := by
  decide +kernel
def t44095 : CertTree := (.conflictDup 5 7 9 11)
theorem t44095_ok : checkTreeNode 12 85 10 [1,2,0,6,0,9,4,0,7,8,5] [] [] t44095 = true := by
  decide +kernel
def t44094 : CertTree := (.conflictDup 3 5 8 10)
theorem t44094_ok : checkTreeNode 12 85 10 [1,2,0,6,9,0,4,0,7,8,5] [] [] t44094 = true := by
  decide +kernel
def t44093 : CertTree := (.conflictDup 2 4 8 10)
theorem t44093_ok : checkTreeNode 12 85 10 [1,2,9,6,0,0,4,0,7,8,5] [] [] t44093 = true := by
  decide +kernel
def t44092 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44092_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,4,0,7,8,5] [9] [] t44092 = true := by
  decide +kernel
def t44091 : CertTree := (.branch false t79985 [(2,t79986),(4,t79987),(7,t79988)])
theorem t44091_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,4,0,7,9,5] [] [] t44091 = true := by
  dsimp only [t44091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79985_ok,t79986_ok,t79987_ok,t79988_ok]
  decide +kernel
def t44090 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t44090_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,4,9,7,0,5] [] [] t44090 = true := by
  decide +kernel
def t44089 : CertTree := (.dual 42 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb524b948389418420a34618830c2)] [])
theorem t44089_ok : checkTreeNode 12 85 10 [1,2,0,6,9,8,4,0,7,0,5] [] [] t44089 = true := by
  decide +kernel
def t44088 : CertTree := (.conflictDup 0 3 5 7)
theorem t44088_ok : checkTreeNode 12 85 10 [1,2,9,6,0,8,4,0,7,0,5] [] [] t44088 = true := by
  decide +kernel
def t44087 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t44087_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,4,0,7,0,5] [9] [] t44087 = true := by
  decide +kernel
def t44086 : CertTree := (.branch false t79981 [(2,t79982),(4,t79983),(7,t79984)])
theorem t44086_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,4,0,9,8,5] [] [] t44086 = true := by
  dsimp only [t44086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79981_ok,t79982_ok,t79983_ok,t79984_ok]
  decide +kernel
def t44085 : CertTree := (.conflictDup 6 8 9 11)
theorem t44085_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,4,9,0,8,5] [] [] t44085 = true := by
  decide +kernel
def t44084 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t44084_ok : checkTreeNode 12 85 10 [1,2,0,6,9,7,4,0,0,8,5] [] [] t44084 = true := by
  decide +kernel
def t44083 : CertTree := (.conflictDup 1 3 5 7)
theorem t44083_ok : checkTreeNode 12 85 10 [1,2,9,6,0,7,4,0,0,8,5] [] [] t44083 = true := by
  decide +kernel
def t44082 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t44082_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,4,0,0,8,5] [9] [] t44082 = true := by
  decide +kernel
def t43964 : CertTree := (.conflictDup 5 7 8 10)
theorem t43964_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,9,8,7,6,5] [] [] t43964 = true := by
  decide +kernel
def t43963 : CertTree := (.conflictDup 4 6 8 10)
theorem t43963_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,0,8,7,6,5] [] [] t43963 = true := by
  decide +kernel
def t43962 : CertTree := (.branch false t79846 [(2,t79847),(4,t79848),(6,t79849)])
theorem t43962_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,0,8,7,6,5] [] [] t43962 = true := by
  dsimp only [t43962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79846_ok,t79847_ok,t79848_ok,t79849_ok]
  decide +kernel
def t43961 : CertTree := (.conflictDup 1 3 9 11)
theorem t43961_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,0,8,7,6,5] [] [] t43961 = true := by
  decide +kernel
def t43960 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t43960_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,0,8,7,6,5] [9] [] t43960 = true := by
  decide +kernel
def t43959 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t43959_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,8,9,7,6,5] [] [] t43959 = true := by
  decide +kernel
def t43958 : CertTree := (.conflictDup 4 6 8 10)
theorem t43958_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,8,0,7,6,5] [] [] t43958 = true := by
  decide +kernel
def t43957 : CertTree := (.branch false t79842 [(2,t79843),(4,t79844),(7,t79845)])
theorem t43957_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,8,0,7,6,5] [] [] t43957 = true := by
  dsimp only [t43957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79842_ok,t79843_ok,t79844_ok,t79845_ok]
  decide +kernel
def t43956 : CertTree := (.conflictDup 1 3 9 11)
theorem t43956_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,8,0,7,6,5] [] [] t43956 = true := by
  decide +kernel
def t43955 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t43955_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,8,0,7,6,5] [9] [] t43955 = true := by
  decide +kernel
def t43954 : CertTree := (.branch false t79838 [(2,t79839),(3,t79840),(6,t79841)])
theorem t43954_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,0,9,7,6,5] [] [] t43954 = true := by
  dsimp only [t43954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79838_ok,t79839_ok,t79840_ok,t79841_ok]
  decide +kernel
def t43953 : CertTree := (.conflictDup 5 7 8 10)
theorem t43953_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,9,0,7,6,5] [] [] t43953 = true := by
  decide +kernel
def t43952 : CertTree := (.branch false t79834 [(2,t79835),(6,t79836),(7,t79837)])
theorem t43952_ok : checkTreeNode 12 85 10 [1,2,0,9,8,4,0,0,7,6,5] [] [] t43952 = true := by
  dsimp only [t43952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79834_ok,t79835_ok,t79836_ok,t79837_ok]
  decide +kernel
def t43951 : CertTree := (.conflictDup 1 3 9 11)
theorem t43951_ok : checkTreeNode 12 85 10 [1,2,9,0,8,4,0,0,7,6,5] [] [] t43951 = true := by
  decide +kernel
def t43950 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t43950_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,0,0,7,6,5] [9] [] t43950 = true := by
  decide +kernel
def t43949 : CertTree := (.branch false t79830 [(2,t79831),(4,t79832),(6,t79833)])
theorem t43949_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,9,7,6,5] [] [] t43949 = true := by
  dsimp only [t43949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79830_ok,t79831_ok,t79832_ok,t79833_ok]
  decide +kernel
def t43948 : CertTree := (.conflictDup 5 7 8 10)
theorem t43948_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,9,0,7,6,5] [] [] t43948 = true := by
  decide +kernel
def t43947 : CertTree := (.conflictDup 4 6 8 10)
theorem t43947_ok : checkTreeNode 12 85 10 [1,2,0,8,9,4,0,0,7,6,5] [] [] t43947 = true := by
  decide +kernel
def t43946 : CertTree := (.conflictDup 1 3 9 11)
theorem t43946_ok : checkTreeNode 12 85 10 [1,2,9,8,0,4,0,0,7,6,5] [] [] t43946 = true := by
  decide +kernel
def t43945 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43945_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,0,7,6,5] [9] [] t43945 = true := by
  decide +kernel
def t43944 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t43944_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,9,7,8,6,5] [] [] t43944 = true := by
  decide +kernel
def t43943 : CertTree := (.branch false t79826 [(2,t79827),(3,t79828),(6,t79829)])
theorem t43943_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,0,7,8,6,5] [] [] t43943 = true := by
  dsimp only [t43943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79826_ok,t79827_ok,t79828_ok,t79829_ok]
  decide +kernel
def t43942 : CertTree := (.branch false t79822 [(2,t79823),(4,t79824),(6,t79825)])
theorem t43942_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,0,7,8,6,5] [] [] t43942 = true := by
  dsimp only [t43942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79822_ok,t79823_ok,t79824_ok,t79825_ok]
  decide +kernel
def t43941 : CertTree := (.conflictDup 1 3 9 11)
theorem t43941_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,0,7,8,6,5] [] [] t43941 = true := by
  decide +kernel
def t43940 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t43940_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,0,7,8,6,5] [9] [] t43940 = true := by
  decide +kernel
def t43939 : CertTree := (.conflictDup 6 8 8 10)
theorem t43939_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,8,7,9,6,5] [] [] t43939 = true := by
  decide +kernel
def t43938 : CertTree := (.branch false t79818 [(2,t79819),(3,t79820),(8,t79821)])
theorem t43938_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,8,7,0,6,5] [] [] t43938 = true := by
  dsimp only [t43938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79818_ok,t79819_ok,t79820_ok,t79821_ok]
  decide +kernel
def t43937 : CertTree := (.branch false t79814 [(2,t79815),(4,t79816),(8,t79817)])
theorem t43937_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,8,7,0,6,5] [] [] t43937 = true := by
  dsimp only [t43937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79814_ok,t79815_ok,t79816_ok,t79817_ok]
  decide +kernel
def t43936 : CertTree := (.conflictDup 1 3 9 11)
theorem t43936_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,8,7,0,6,5] [] [] t43936 = true := by
  decide +kernel
def t43935 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t43935_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,8,7,0,6,5] [9] [] t43935 = true := by
  decide +kernel
def t43934 : CertTree := (.branch false t79810 [(2,t79811),(3,t79812),(6,t79813)])
theorem t43934_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,0,7,9,6,5] [] [] t43934 = true := by
  dsimp only [t43934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79810_ok,t79811_ok,t79812_ok,t79813_ok]
  decide +kernel
def t43933 : CertTree := (.branch false t79806 [(2,t79807),(3,t79808),(8,t79809)])
theorem t43933_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,9,7,0,6,5] [] [] t43933 = true := by
  dsimp only [t43933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79806_ok,t79807_ok,t79808_ok,t79809_ok]
  decide +kernel
def t43932 : CertTree := (.branch false t79802 [(2,t79803),(6,t79804),(8,t79805)])
theorem t43932_ok : checkTreeNode 12 85 10 [1,2,0,9,8,4,0,7,0,6,5] [] [] t43932 = true := by
  dsimp only [t43932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79802_ok,t79803_ok,t79804_ok,t79805_ok]
  decide +kernel
def t43931 : CertTree := (.conflictDup 1 3 9 11)
theorem t43931_ok : checkTreeNode 12 85 10 [1,2,9,0,8,4,0,7,0,6,5] [] [] t43931 = true := by
  decide +kernel
def t43930 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t43930_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,0,7,0,6,5] [9] [] t43930 = true := by
  decide +kernel
def t43929 : CertTree := (.branch false t79798 [(2,t79799),(4,t79800),(6,t79801)])
theorem t43929_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,7,9,6,5] [] [] t43929 = true := by
  dsimp only [t43929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79798_ok,t79799_ok,t79800_ok,t79801_ok]
  decide +kernel
def t43928 : CertTree := (.branch false t79794 [(2,t79795),(4,t79796),(8,t79797)])
theorem t43928_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,9,7,0,6,5] [] [] t43928 = true := by
  dsimp only [t43928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79794_ok,t79795_ok,t79796_ok,t79797_ok]
  decide +kernel
def t43927 : CertTree := (.branch false t79790 [(2,t79791),(6,t79792),(8,t79793)])
theorem t43927_ok : checkTreeNode 12 85 10 [1,2,0,8,9,4,0,7,0,6,5] [] [] t43927 = true := by
  dsimp only [t43927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79790_ok,t79791_ok,t79792_ok,t79793_ok]
  decide +kernel
def t43926 : CertTree := (.conflictDup 1 3 9 11)
theorem t43926_ok : checkTreeNode 12 85 10 [1,2,9,8,0,4,0,7,0,6,5] [] [] t43926 = true := by
  decide +kernel
def t43925 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43925_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,7,0,6,5] [9] [] t43925 = true := by
  decide +kernel
def t43924 : CertTree := (.branch false t79786 [(2,t79787),(4,t79788),(6,t79789)])
theorem t43924_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,9,8,6,5] [] [] t43924 = true := by
  dsimp only [t43924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79786_ok,t79787_ok,t79788_ok,t79789_ok]
  decide +kernel
def t43923 : CertTree := (.branch false t79782 [(2,t79783),(4,t79784),(7,t79785)])
theorem t43923_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,9,0,8,6,5] [] [] t43923 = true := by
  dsimp only [t43923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79782_ok,t79783_ok,t79784_ok,t79785_ok]
  decide +kernel
def t43922 : CertTree := (.branch false t79778 [(2,t79779),(6,t79780),(7,t79781)])
theorem t43922_ok : checkTreeNode 12 85 10 [1,2,0,7,9,4,0,0,8,6,5] [] [] t43922 = true := by
  dsimp only [t43922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79778_ok,t79779_ok,t79780_ok,t79781_ok]
  decide +kernel
def t43921 : CertTree := (.conflictDup 1 3 9 11)
theorem t43921_ok : checkTreeNode 12 85 10 [1,2,9,7,0,4,0,0,8,6,5] [] [] t43921 = true := by
  decide +kernel
def t43920 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43920_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,0,8,6,5] [9] [] t43920 = true := by
  decide +kernel
def t43919 : CertTree := (.branch false t79774 [(2,t79775),(4,t79776),(6,t79777)])
theorem t43919_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,8,9,6,5] [] [] t43919 = true := by
  dsimp only [t43919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79774_ok,t79775_ok,t79776_ok,t79777_ok]
  decide +kernel
def t43918 : CertTree := (.branch false t79770 [(2,t79771),(4,t79772),(8,t79773)])
theorem t43918_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,9,8,0,6,5] [] [] t43918 = true := by
  dsimp only [t43918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79770_ok,t79771_ok,t79772_ok,t79773_ok]
  decide +kernel
def t43917 : CertTree := (.branch false t79766 [(2,t79767),(6,t79768),(8,t79769)])
theorem t43917_ok : checkTreeNode 12 85 10 [1,2,0,7,9,4,0,8,0,6,5] [] [] t43917 = true := by
  dsimp only [t43917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79766_ok,t79767_ok,t79768_ok,t79769_ok]
  decide +kernel
def t43916 : CertTree := (.conflictDup 1 3 9 11)
theorem t43916_ok : checkTreeNode 12 85 10 [1,2,9,7,0,4,0,8,0,6,5] [] [] t43916 = true := by
  decide +kernel
def t43915 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43915_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,8,0,6,5] [9] [] t43915 = true := by
  decide +kernel
def t43914 : CertTree := (.branch false t79762 [(2,t79763),(4,t79764),(7,t79765)])
theorem t43914_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,8,0,9,6,5] [] [] t43914 = true := by
  dsimp only [t43914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79762_ok,t79763_ok,t79764_ok,t79765_ok]
  decide +kernel
def t43913 : CertTree := (.branch false t79758 [(2,t79759),(4,t79760),(8,t79761)])
theorem t43913_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,8,9,0,6,5] [] [] t43913 = true := by
  dsimp only [t43913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79758_ok,t79759_ok,t79760_ok,t79761_ok]
  decide +kernel
def t43912 : CertTree := (.branch false t79754 [(2,t79755),(7,t79756),(8,t79757)])
theorem t43912_ok : checkTreeNode 12 85 10 [1,2,0,7,9,4,8,0,0,6,5] [] [] t43912 = true := by
  dsimp only [t43912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79754_ok,t79755_ok,t79756_ok,t79757_ok]
  decide +kernel
def t43911 : CertTree := (.conflictDup 1 3 9 11)
theorem t43911_ok : checkTreeNode 12 85 10 [1,2,9,7,0,4,8,0,0,6,5] [] [] t43911 = true := by
  decide +kernel
def t43910 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t43910_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,8,0,0,6,5] [9] [] t43910 = true := by
  decide +kernel
def t43909 : CertTree := (.conflictDup 3 5 8 10)
theorem t43909_ok : checkTreeNode 12 85 10 [1,2,0,7,8,4,0,0,9,6,5] [] [] t43909 = true := by
  decide +kernel
def t43908 : CertTree := (.branch false t79750 [(2,t79751),(6,t79752),(8,t79753)])
theorem t43908_ok : checkTreeNode 12 85 10 [1,2,0,7,8,4,0,9,0,6,5] [] [] t43908 = true := by
  dsimp only [t43908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79750_ok,t79751_ok,t79752_ok,t79753_ok]
  decide +kernel
def t43907 : CertTree := (.branch false t79746 [(2,t79747),(7,t79748),(8,t79749)])
theorem t43907_ok : checkTreeNode 12 85 10 [1,2,0,7,8,4,9,0,0,6,5] [] [] t43907 = true := by
  dsimp only [t43907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79746_ok,t79747_ok,t79748_ok,t79749_ok]
  decide +kernel
def t43906 : CertTree := (.conflictDup 1 3 9 11)
theorem t43906_ok : checkTreeNode 12 85 10 [1,2,9,7,8,4,0,0,0,6,5] [] [] t43906 = true := by
  decide +kernel
def t43905 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t43905_ok : checkTreeNode 12 85 10 [1,2,0,7,8,4,0,0,0,6,5] [9] [] t43905 = true := by
  decide +kernel
def t22298 : CertTree := (.branch false t44102 [(2,t44103),(4,t44104),(5,t44105),(7,t44106)])
theorem t22298_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,4,0,8,7,5] [] [] t22298 = true := by
  dsimp only [t22298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44102_ok,t44103_ok,t44104_ok,t44105_ok,t44106_ok]
  decide +kernel
def t22297 : CertTree := (.conflictDup 6 8 9 11)
theorem t22297_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,4,8,0,7,5] [] [] t22297 = true := by
  decide +kernel
def t22296 : CertTree := (.conflictDup 5 7 9 11)
theorem t22296_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,4,0,0,7,5] [] [] t22296 = true := by
  decide +kernel
def t22295 : CertTree := (.branch false t44097 [(2,t44098),(5,t44099),(7,t44100),(8,t44101)])
theorem t22295_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,4,0,0,7,5] [] [] t22295 = true := by
  dsimp only [t22295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44097_ok,t44098_ok,t44099_ok,t44100_ok,t44101_ok]
  decide +kernel
def t22294 : CertTree := (.dual 20 [(1,p 0x2e990838f3c52902946),(4,p 0x5d121071e314a),(2,p 0x55121071a294a),(2,p 0x21081a294a),(3,p 0x8420294a)] [])
theorem t22294_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,4,0,0,7,5] [] [] t22294 = true := by
  decide +kernel
def t22293 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t22293_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,4,0,0,7,5] [8] [] t22293 = true := by
  decide +kernel
def t22292 : CertTree := (.branch false t44092 [(2,t44093),(4,t44094),(5,t44095),(7,t44096)])
theorem t22292_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,4,0,7,8,5] [] [] t22292 = true := by
  dsimp only [t22292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44092_ok,t44093_ok,t44094_ok,t44095_ok,t44096_ok]
  decide +kernel
def t22291 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e314824418820c2)] [])
theorem t22291_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,4,8,7,0,5] [] [] t22291 = true := by
  decide +kernel
def t22290 : CertTree := (.branch false t44087 [(2,t44088),(4,t44089),(7,t44090),(9,t44091)])
theorem t22290_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,4,0,7,0,5] [] [] t22290 = true := by
  dsimp only [t22290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44087_ok,t44088_ok,t44089_ok,t44090_ok,t44091_ok]
  decide +kernel
def t22289 : CertTree := (.dual 9999 [(833,p 0x172d492e520e4c831439882c518828c2),(278,p 0x172d492a4a0e44731439882c518828c2),(556,p 0xa528318c)] [])
theorem t22289_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,4,0,7,0,5] [] [] t22289 = true := by
  decide +kernel
def t22288 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t22288_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,4,0,7,0,5] [] [] t22288 = true := by
  decide +kernel
def t22287 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t22287_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,4,0,7,0,5] [8] [] t22287 = true := by
  decide +kernel
def t22286 : CertTree := (.branch false t44082 [(2,t44083),(4,t44084),(7,t44085),(8,t44086)])
theorem t22286_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,4,0,0,8,5] [] [] t22286 = true := by
  dsimp only [t22286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44082_ok,t44083_ok,t44084_ok,t44085_ok,t44086_ok]
  decide +kernel
def t22285 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t22285_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,4,0,8,0,5] [] [] t22285 = true := by
  decide +kernel
def t22284 : CertTree := (.dual 10000 [(290,p 0x175cb4a05a4e292622414834618830c2),(145,p 0x175cb4a05a4e29262241482c518828c2),(869,p 0xbae525025271e314824418820c2)] [])
theorem t22284_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,4,8,0,0,5] [] [] t22284 = true := by
  decide +kernel
def t22283 : CertTree := (.dual 10002 [(238,p 0x175d72d0716830941442083c718838c2),(714,p 0x5d754941c4a0c24418820c2),(358,p 0x5d74c841c420c24418820c2),(476,p 0x2a4a52),(2143,p 0x5294)] [])
theorem t22283_ok : checkTreeNode 12 85 9 [1,2,0,6,8,7,4,0,0,0,5] [] [] t22283 = true := by
  decide +kernel
def t22282 : CertTree := (.conflictDup 0 3 5 7)
theorem t22282_ok : checkTreeNode 12 85 9 [1,2,8,6,0,7,4,0,0,0,5] [] [] t22282 = true := by
  decide +kernel
def t22281 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t22281_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,4,0,0,0,5] [8] [] t22281 = true := by
  decide +kernel
def t22196 : CertTree := (.branch false t43960 [(2,t43961),(3,t43962),(4,t43963),(6,t43964)])
theorem t22196_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,8,7,6,5] [] [] t22196 = true := by
  dsimp only [t22196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43960_ok,t43961_ok,t43962_ok,t43963_ok,t43964_ok]
  decide +kernel
def t22195 : CertTree := (.branch false t43955 [(2,t43956),(3,t43957),(4,t43958),(7,t43959)])
theorem t22195_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,8,0,7,6,5] [] [] t22195 = true := by
  dsimp only [t22195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43955_ok,t43956_ok,t43957_ok,t43958_ok,t43959_ok]
  decide +kernel
def t22194 : CertTree := (.branch false t43950 [(2,t43951),(3,t43952),(6,t43953),(7,t43954)])
theorem t22194_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,0,0,7,6,5] [] [] t22194 = true := by
  dsimp only [t22194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43950_ok,t43951_ok,t43952_ok,t43953_ok,t43954_ok]
  decide +kernel
def t22193 : CertTree := (.branch false t43945 [(2,t43946),(4,t43947),(6,t43948),(7,t43949)])
theorem t22193_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,0,0,7,6,5] [] [] t22193 = true := by
  dsimp only [t22193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43945_ok,t43946_ok,t43947_ok,t43948_ok,t43949_ok]
  decide +kernel
def t22192 : CertTree := (.conflictDup 0 3 9 11)
theorem t22192_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,0,0,7,6,5] [] [] t22192 = true := by
  decide +kernel
def t22191 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t22191_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,0,7,6,5] [8] [] t22191 = true := by
  decide +kernel
def t22190 : CertTree := (.branch false t43940 [(2,t43941),(3,t43942),(4,t43943),(6,t43944)])
theorem t22190_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,7,8,6,5] [] [] t22190 = true := by
  dsimp only [t22190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43940_ok,t43941_ok,t43942_ok,t43943_ok,t43944_ok]
  decide +kernel
def t22189 : CertTree := (.branch false t43935 [(2,t43936),(3,t43937),(4,t43938),(8,t43939)])
theorem t22189_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,8,7,0,6,5] [] [] t22189 = true := by
  dsimp only [t22189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43935_ok,t43936_ok,t43937_ok,t43938_ok,t43939_ok]
  decide +kernel
def t22188 : CertTree := (.branch false t43930 [(2,t43931),(3,t43932),(6,t43933),(8,t43934)])
theorem t22188_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,0,7,0,6,5] [] [] t22188 = true := by
  dsimp only [t22188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43930_ok,t43931_ok,t43932_ok,t43933_ok,t43934_ok]
  decide +kernel
def t22187 : CertTree := (.branch false t43925 [(2,t43926),(4,t43927),(6,t43928),(8,t43929)])
theorem t22187_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,0,7,0,6,5] [] [] t22187 = true := by
  dsimp only [t22187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43925_ok,t43926_ok,t43927_ok,t43928_ok,t43929_ok]
  decide +kernel
def t22186 : CertTree := (.conflictDup 0 3 9 11)
theorem t22186_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,0,7,0,6,5] [] [] t22186 = true := by
  decide +kernel
def t22185 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t22185_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,7,0,6,5] [8] [] t22185 = true := by
  decide +kernel
def t22184 : CertTree := (.branch false t43920 [(2,t43921),(4,t43922),(6,t43923),(7,t43924)])
theorem t22184_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,0,8,6,5] [] [] t22184 = true := by
  dsimp only [t22184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43920_ok,t43921_ok,t43922_ok,t43923_ok,t43924_ok]
  decide +kernel
def t22183 : CertTree := (.branch false t43915 [(2,t43916),(4,t43917),(6,t43918),(8,t43919)])
theorem t22183_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,8,0,6,5] [] [] t22183 = true := by
  dsimp only [t22183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43915_ok,t43916_ok,t43917_ok,t43918_ok,t43919_ok]
  decide +kernel
def t22182 : CertTree := (.branch false t43910 [(2,t43911),(4,t43912),(7,t43913),(8,t43914)])
theorem t22182_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,8,0,0,6,5] [] [] t22182 = true := by
  dsimp only [t22182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43910_ok,t43911_ok,t43912_ok,t43913_ok,t43914_ok]
  decide +kernel
def t22181 : CertTree := (.branch false t43905 [(2,t43906),(6,t43907),(7,t43908),(8,t43909)])
theorem t22181_ok : checkTreeNode 12 85 9 [1,2,0,7,8,4,0,0,0,6,5] [] [] t22181 = true := by
  dsimp only [t22181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43905_ok,t43906_ok,t43907_ok,t43908_ok,t43909_ok]
  decide +kernel
def t22180 : CertTree := (.conflictDup 0 3 9 11)
theorem t22180_ok : checkTreeNode 12 85 9 [1,2,8,7,0,4,0,0,0,6,5] [] [] t22180 = true := by
  decide +kernel
def t22179 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t22179_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,0,0,6,5] [8] [] t22179 = true := by
  decide +kernel
def t10790 : CertTree := (.branch false t22293 [(2,t22294),(4,t22295),(5,t22296),(7,t22297),(8,t22298)])
theorem t10790_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,4,0,0,7,5] [] [] t10790 = true := by
  dsimp only [t10790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22293_ok,t22294_ok,t22295_ok,t22296_ok,t22297_ok,t22298_ok]
  decide +kernel
def t10789 : CertTree := (.branch false t22287 [(2,t22288),(4,t22289),(5,t22290),(7,t22291),(9,t22292)])
theorem t10789_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,4,0,7,0,5] [] [] t10789 = true := by
  dsimp only [t10789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22287_ok,t22288_ok,t22289_ok,t22290_ok,t22291_ok,t22292_ok]
  decide +kernel
def t10788 : CertTree := (.dual 10000 [(667,p 0x2eb96940a49c9a239482c518828c2),(666,p 0x2eb94940949c89e314824418820c2)] [])
theorem t10788_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,4,7,0,0,5] [] [] t10788 = true := by
  decide +kernel
def t10787 : CertTree := (.branch false t22281 [(2,t22282),(4,t22283),(7,t22284),(8,t22285),(9,t22286)])
theorem t10787_ok : checkTreeNode 12 85 8 [1,2,0,6,0,7,4,0,0,0,5] [] [] t10787 = true := by
  dsimp only [t10787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22281_ok,t22282_ok,t22283_ok,t22284_ok,t22285_ok,t22286_ok]
  decide +kernel
def t10786 : CertTree := (.dual 9999 [(833,p 0x2ebae520e4c831439882c518828c2),(278,p 0x2ebaa4a0e44731439882c518828c2),(556,p 0x5494a4318c),(277,p 0x2a4a52)] [])
theorem t10786_ok : checkTreeNode 12 85 8 [1,2,0,6,7,0,4,0,0,0,5] [] [] t10786 = true := by
  decide +kernel
def t10785 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t10785_ok : checkTreeNode 12 85 8 [1,2,7,6,0,0,4,0,0,0,5] [] [] t10785 = true := by
  decide +kernel
def t10784 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t10784_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,4,0,0,0,5] [7] [] t10784 = true := by
  decide +kernel
def t10727 : CertTree := (.branch false t22191 [(2,t22192),(3,t22193),(4,t22194),(6,t22195),(7,t22196)])
theorem t10727_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,0,7,6,5] [] [] t10727 = true := by
  dsimp only [t10727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22191_ok,t22192_ok,t22193_ok,t22194_ok,t22195_ok,t22196_ok]
  decide +kernel
def t10726 : CertTree := (.branch false t22185 [(2,t22186),(3,t22187),(4,t22188),(6,t22189),(8,t22190)])
theorem t10726_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,7,0,6,5] [] [] t10726 = true := by
  dsimp only [t10726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22185_ok,t22186_ok,t22187_ok,t22188_ok,t22189_ok,t22190_ok]
  decide +kernel
def t10725 : CertTree := (.conflictDup 5 7 9 11)
theorem t10725_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,7,0,0,6,5] [] [] t10725 = true := by
  decide +kernel
def t10724 : CertTree := (.conflictDup 4 6 9 11)
theorem t10724_ok : checkTreeNode 12 85 8 [1,2,0,0,7,4,0,0,0,6,5] [] [] t10724 = true := by
  decide +kernel
def t10723 : CertTree := (.branch false t22179 [(2,t22180),(4,t22181),(6,t22182),(7,t22183),(8,t22184)])
theorem t10723_ok : checkTreeNode 12 85 8 [1,2,0,7,0,4,0,0,0,6,5] [] [] t10723 = true := by
  dsimp only [t10723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22179_ok,t22180_ok,t22181_ok,t22182_ok,t22183_ok,t22184_ok]
  decide +kernel
def t10722 : CertTree := (.dual 8 [(1,p 0x175d120e61e68841842082102),(1,p 0x1544f1ce61a2108),(1,p 0x111ce7162108)] [])
theorem t10722_ok : checkTreeNode 12 85 8 [1,2,7,0,0,4,0,0,0,6,5] [] [] t10722 = true := by
  decide +kernel
def t10721 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t10721_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,0,0,6,5] [7] [] t10721 = true := by
  decide +kernel
def t4414 : CertTree := (.branch false t10784 [(2,t10785),(4,t10786),(5,t10787),(7,t10788),(8,t10789),(9,t10790)])
theorem t4414_ok : checkTreeNode 12 85 7 [1,2,0,6,0,0,4,0,0,0,5] [] [] t4414 = true := by
  dsimp only [t4414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10784_ok,t10785_ok,t10786_ok,t10787_ok,t10788_ok,t10789_ok,t10790_ok]
  decide +kernel
def t4413 : CertTree := (.dual 10001 [(1667,p 0x5d74c941c79e58841842082102),(1666,p 0x5d344841c7962108)] [])
theorem t4413_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,4,0,0,0,5] [] [] t4413 = true := by
  decide +kernel
def t4412 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f34518828c2),(1,p 0xbaeb9283913cd2c418820c2),(2,p 0xbaeb9083913cd24418820c2),(3,p 0xbae890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t4412_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,4,0,0,0,5] [6] [] t4412 = true := by
  decide +kernel
def t4379 : CertTree := (.branch false t10721 [(2,t10722),(3,t10723),(4,t10724),(6,t10725),(7,t10726),(8,t10727)])
theorem t4379_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,0,0,6,5] [] [] t4379 = true := by
  dsimp only [t4379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10721_ok,t10722_ok,t10723_ok,t10724_ok,t10725_ok,t10726_ok,t10727_ok]
  decide +kernel
end Pure12L85
