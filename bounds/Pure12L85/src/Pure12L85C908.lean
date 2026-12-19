import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211120 : CertTree := (.conflictDup 0 4 6 11)
theorem t211120_ok : checkTreeNode 12 85 18 [2,4,17,11,1,13,7,9,10,5,3] [] [] t211120 = true := by
  decide +kernel
def t211119 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211119_ok : checkTreeNode 12 85 18 [2,4,0,11,1,13,7,9,10,5,3] [17] [] t211119 = true := by
  decide +kernel
def t210902 : CertTree := (.conflictDup 0 4 7 11)
theorem t210902_ok : checkTreeNode 12 85 17 [2,4,16,10,1,12,7,15,9,5,3] [] [] t210902 = true := by
  decide +kernel
def t210901 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210901_ok : checkTreeNode 12 85 17 [2,4,0,10,1,12,7,15,9,5,3] [16] [] t210901 = true := by
  decide +kernel
def t210900 : CertTree := (.branch false t211119 [(2,t211120)])
theorem t210900_ok : checkTreeNode 12 85 17 [2,4,0,11,1,13,7,9,10,5,3] [] [] t210900 = true := by
  dsimp only [t210900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211119_ok,t211120_ok]
  decide +kernel
def t210899 : CertTree := (.conflictDup 3 5 8 10)
theorem t210899_ok : checkTreeNode 12 85 17 [2,4,7,16,1,14,10,9,12,5,3] [] [] t210899 = true := by
  decide +kernel
def t210898 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210898_ok : checkTreeNode 12 85 17 [2,4,7,0,1,14,10,9,12,5,3] [16] [] t210898 = true := by
  decide +kernel
def t210897 : CertTree := (.conflictDup 3 5 8 10)
theorem t210897_ok : checkTreeNode 12 85 17 [2,4,7,16,1,14,9,10,12,5,3] [] [] t210897 = true := by
  decide +kernel
def t210896 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210896_ok : checkTreeNode 12 85 17 [2,4,7,0,1,14,9,10,12,5,3] [16] [] t210896 = true := by
  decide +kernel
def t210164 : CertTree := (.branch false t210901 [(2,t210902)])
theorem t210164_ok : checkTreeNode 12 85 16 [2,4,0,10,1,12,7,15,9,5,3] [] [] t210164 = true := by
  dsimp only [t210164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210901_ok,t210902_ok]
  decide +kernel
def t210163 : CertTree := (.conflictDup 1 3 5 7)
theorem t210163_ok : checkTreeNode 12 85 16 [2,4,15,10,1,12,7,0,9,5,3] [] [] t210163 = true := by
  decide +kernel
def t210162 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210162_ok : checkTreeNode 12 85 16 [2,4,0,10,1,12,7,0,9,5,3] [15] [] t210162 = true := by
  decide +kernel
def t210161 : CertTree := (.advance 6 8 t210900)
theorem t210161_ok : checkTreeNode 12 85 16 [2,4,0,11,1,13,7,9,10,5,3] [] [] t210161 = true := by
  dsimp only [t210161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210900_ok]
  decide +kernel
def t210160 : CertTree := (.branch false t210898 [(3,t210899)])
theorem t210160_ok : checkTreeNode 12 85 16 [2,4,7,0,1,14,10,9,12,5,3] [] [] t210160 = true := by
  dsimp only [t210160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210898_ok,t210899_ok]
  decide +kernel
def t210159 : CertTree := (.branch false t210896 [(3,t210897)])
theorem t210159_ok : checkTreeNode 12 85 16 [2,4,7,0,1,14,9,10,12,5,3] [] [] t210159 = true := by
  dsimp only [t210159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210896_ok,t210897_ok]
  decide +kernel
def t210065 : CertTree := (.conflictDup 3 5 8 11)
theorem t210065_ok : checkTreeNode 12 85 16 [4,1,13,11,12,9,7,3,15,6,2] [] [] t210065 = true := by
  decide +kernel
def t210064 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210064_ok : checkTreeNode 12 85 16 [4,1,13,11,12,9,7,3,0,6,2] [15] [] t210064 = true := by
  decide +kernel
def t210063 : CertTree := (.conflictDup 4 6 8 10)
theorem t210063_ok : checkTreeNode 12 85 16 [4,1,13,11,9,12,7,3,15,6,2] [] [] t210063 = true := by
  decide +kernel
def t210062 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210062_ok : checkTreeNode 12 85 16 [4,1,13,11,9,12,7,3,0,6,2] [15] [] t210062 = true := by
  decide +kernel
def t207833 : CertTree := (.branch false t210162 [(2,t210163),(7,t210164)])
theorem t207833_ok : checkTreeNode 12 85 15 [2,4,0,10,1,12,7,0,9,5,3] [] [] t207833 = true := by
  dsimp only [t207833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210162_ok,t210163_ok,t210164_ok]
  decide +kernel
def t207832 : CertTree := (.advance 8 10 t210161)
theorem t207832_ok : checkTreeNode 12 85 15 [2,4,0,11,1,13,7,9,10,5,3] [] [] t207832 = true := by
  dsimp only [t207832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210161_ok]
  decide +kernel
def t207831 : CertTree := (.conflictDup 3 6 7 9)
theorem t207831_ok : checkTreeNode 12 85 15 [2,4,0,12,1,10,7,9,14,5,3] [] [] t207831 = true := by
  decide +kernel
def t207830 : CertTree := (.conflictDup 2 4 5 8)
theorem t207830_ok : checkTreeNode 12 85 15 [2,4,14,12,1,10,7,9,0,5,3] [] [] t207830 = true := by
  decide +kernel
def t207829 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207829_ok : checkTreeNode 12 85 15 [2,4,0,12,1,10,7,9,0,5,3] [14] [] t207829 = true := by
  decide +kernel
def t207828 : CertTree := (.conflictDup 5 7 8 10)
theorem t207828_ok : checkTreeNode 12 85 15 [2,4,0,10,1,12,7,9,14,5,3] [] [] t207828 = true := by
  decide +kernel
def t207827 : CertTree := (.conflictDup 1 4 5 8)
theorem t207827_ok : checkTreeNode 12 85 15 [2,4,14,10,1,12,7,9,0,5,3] [] [] t207827 = true := by
  decide +kernel
def t207826 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207826_ok : checkTreeNode 12 85 15 [2,4,0,10,1,12,7,9,0,5,3] [14] [] t207826 = true := by
  decide +kernel
def t207825 : CertTree := (.conflictDup 3 6 8 11)
theorem t207825_ok : checkTreeNode 12 85 15 [2,4,0,12,1,9,7,11,14,5,3] [] [] t207825 = true := by
  decide +kernel
def t207824 : CertTree := (.conflictDup 1 3 6 8)
theorem t207824_ok : checkTreeNode 12 85 15 [2,4,14,12,1,9,7,11,0,5,3] [] [] t207824 = true := by
  decide +kernel
def t207823 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207823_ok : checkTreeNode 12 85 15 [2,4,0,12,1,9,7,11,0,5,3] [14] [] t207823 = true := by
  decide +kernel
def t207822 : CertTree := (.conflictDup 3 6 8 11)
theorem t207822_ok : checkTreeNode 12 85 15 [2,4,0,9,1,12,7,11,14,5,3] [] [] t207822 = true := by
  decide +kernel
def t207821 : CertTree := (.conflictDup 1 3 6 8)
theorem t207821_ok : checkTreeNode 12 85 15 [2,4,14,9,1,12,7,11,0,5,3] [] [] t207821 = true := by
  decide +kernel
def t207820 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207820_ok : checkTreeNode 12 85 15 [2,4,0,9,1,12,7,11,0,5,3] [14] [] t207820 = true := by
  decide +kernel
def t207819 : CertTree := (.advance 4 6 t210160)
theorem t207819_ok : checkTreeNode 12 85 15 [2,4,7,0,1,14,10,9,12,5,3] [] [] t207819 = true := by
  dsimp only [t207819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210160_ok]
  decide +kernel
def t207818 : CertTree := (.conflictDup 1 5 7 10)
theorem t207818_ok : checkTreeNode 12 85 15 [2,4,7,14,1,0,10,9,12,5,3] [] [] t207818 = true := by
  decide +kernel
def t207817 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207817_ok : checkTreeNode 12 85 15 [2,4,7,0,1,0,10,9,12,5,3] [14] [] t207817 = true := by
  decide +kernel
def t207816 : CertTree := (.advance 4 6 t210159)
theorem t207816_ok : checkTreeNode 12 85 15 [2,4,7,0,1,14,9,10,12,5,3] [] [] t207816 = true := by
  dsimp only [t207816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210159_ok]
  decide +kernel
def t207815 : CertTree := (.conflictDup 0 4 7 10)
theorem t207815_ok : checkTreeNode 12 85 15 [2,4,7,14,1,0,9,10,12,5,3] [] [] t207815 = true := by
  decide +kernel
def t207814 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207814_ok : checkTreeNode 12 85 15 [2,4,7,0,1,0,9,10,12,5,3] [14] [] t207814 = true := by
  decide +kernel
def t207605 : CertTree := (.branch false t210064 [(8,t210065)])
theorem t207605_ok : checkTreeNode 12 85 15 [4,1,13,11,12,9,7,3,0,6,2] [] [] t207605 = true := by
  dsimp only [t207605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210064_ok,t210065_ok]
  decide +kernel
def t207604 : CertTree := (.branch false t210062 [(8,t210063)])
theorem t207604_ok : checkTreeNode 12 85 15 [4,1,13,11,9,12,7,3,0,6,2] [] [] t207604 = true := by
  dsimp only [t207604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210062_ok,t210063_ok]
  decide +kernel
def t201187 : CertTree := (.conflictDup 4 6 8 10)
theorem t201187_ok : checkTreeNode 12 85 14 [2,4,0,10,1,13,7,12,9,5,3] [] [] t201187 = true := by
  decide +kernel
def t201186 : CertTree := (.conflictDup 1 3 8 11)
theorem t201186_ok : checkTreeNode 12 85 14 [2,4,13,10,1,0,7,12,9,5,3] [] [] t201186 = true := by
  decide +kernel
def t201185 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201185_ok : checkTreeNode 12 85 14 [2,4,0,10,1,0,7,12,9,5,3] [13] [] t201185 = true := by
  decide +kernel
def t201184 : CertTree := (.advance 8 10 t207833)
theorem t201184_ok : checkTreeNode 12 85 14 [2,4,0,10,1,12,7,0,9,5,3] [] [] t201184 = true := by
  dsimp only [t201184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207833_ok]
  decide +kernel
def t201183 : CertTree := (.advance 4 6 t207832)
theorem t201183_ok : checkTreeNode 12 85 14 [2,4,0,11,1,13,7,9,10,5,3] [] [] t201183 = true := by
  dsimp only [t201183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207832_ok]
  decide +kernel
def t201182 : CertTree := (.conflictDup 2 4 7 10)
theorem t201182_ok : checkTreeNode 12 85 14 [2,4,13,11,1,0,7,9,10,5,3] [] [] t201182 = true := by
  decide +kernel
def t201181 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201181_ok : checkTreeNode 12 85 14 [2,4,0,11,1,0,7,9,10,5,3] [13] [] t201181 = true := by
  decide +kernel
def t201180 : CertTree := (.branch false t207829 [(2,t207830),(8,t207831)])
theorem t201180_ok : checkTreeNode 12 85 14 [2,4,0,12,1,10,7,9,0,5,3] [] [] t201180 = true := by
  dsimp only [t201180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207829_ok,t207830_ok,t207831_ok]
  decide +kernel
def t201179 : CertTree := (.conflictDup 5 7 8 11)
theorem t201179_ok : checkTreeNode 12 85 14 [2,4,0,10,1,13,7,9,12,5,3] [] [] t201179 = true := by
  decide +kernel
def t201178 : CertTree := (.conflictDup 1 3 8 10)
theorem t201178_ok : checkTreeNode 12 85 14 [2,4,13,10,1,0,7,9,12,5,3] [] [] t201178 = true := by
  decide +kernel
def t201177 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201177_ok : checkTreeNode 12 85 14 [2,4,0,10,1,0,7,9,12,5,3] [13] [] t201177 = true := by
  decide +kernel
def t201176 : CertTree := (.branch false t207826 [(2,t207827),(8,t207828)])
theorem t201176_ok : checkTreeNode 12 85 14 [2,4,0,10,1,12,7,9,0,5,3] [] [] t201176 = true := by
  dsimp only [t201176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207826_ok,t207827_ok,t207828_ok]
  decide +kernel
def t201175 : CertTree := (.branch false t207823 [(2,t207824),(8,t207825)])
theorem t201175_ok : checkTreeNode 12 85 14 [2,4,0,12,1,9,7,11,0,5,3] [] [] t201175 = true := by
  dsimp only [t201175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207823_ok,t207824_ok,t207825_ok]
  decide +kernel
def t201174 : CertTree := (.conflictDup 5 7 8 11)
theorem t201174_ok : checkTreeNode 12 85 14 [2,4,0,9,1,13,7,11,12,5,3] [] [] t201174 = true := by
  decide +kernel
def t201173 : CertTree := (.conflictDup 1 3 8 10)
theorem t201173_ok : checkTreeNode 12 85 14 [2,4,13,9,1,0,7,11,12,5,3] [] [] t201173 = true := by
  decide +kernel
def t201172 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201172_ok : checkTreeNode 12 85 14 [2,4,0,9,1,0,7,11,12,5,3] [13] [] t201172 = true := by
  decide +kernel
def t201171 : CertTree := (.branch false t207820 [(2,t207821),(8,t207822)])
theorem t201171_ok : checkTreeNode 12 85 14 [2,4,0,9,1,12,7,11,0,5,3] [] [] t201171 = true := by
  dsimp only [t201171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207820_ok,t207821_ok,t207822_ok]
  decide +kernel
def t201170 : CertTree := (.branch false t207817 [(3,t207818),(5,t207819)])
theorem t201170_ok : checkTreeNode 12 85 14 [2,4,7,0,1,0,10,9,12,5,3] [] [] t201170 = true := by
  dsimp only [t201170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207817_ok,t207818_ok,t207819_ok]
  decide +kernel
def t201169 : CertTree := (.branch false t207814 [(3,t207815),(5,t207816)])
theorem t201169_ok : checkTreeNode 12 85 14 [2,4,7,0,1,0,9,10,12,5,3] [] [] t201169 = true := by
  dsimp only [t201169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207814_ok,t207815_ok,t207816_ok]
  decide +kernel
def t200745 : CertTree := (.conflictDup 5 8 8 10)
theorem t200745_ok : checkTreeNode 12 85 14 [4,1,0,12,11,9,7,3,13,6,2] [] [] t200745 = true := by
  decide +kernel
def t200744 : CertTree := (.conflictDup 0 4 4 8)
theorem t200744_ok : checkTreeNode 12 85 14 [4,1,13,12,11,9,7,3,0,6,2] [] [] t200744 = true := by
  decide +kernel
def t200743 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200743_ok : checkTreeNode 12 85 14 [4,1,0,12,11,9,7,3,0,6,2] [13] [] t200743 = true := by
  decide +kernel
def t200742 : CertTree := (.conflictDup 4 6 8 11)
theorem t200742_ok : checkTreeNode 12 85 14 [4,1,0,11,12,9,7,3,13,6,2] [] [] t200742 = true := by
  decide +kernel
def t200741 : CertTree := (.advance 1 3 t207605)
theorem t200741_ok : checkTreeNode 12 85 14 [4,1,13,11,12,9,7,3,0,6,2] [] [] t200741 = true := by
  dsimp only [t200741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207605_ok]
  decide +kernel
def t200740 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200740_ok : checkTreeNode 12 85 14 [4,1,0,11,12,9,7,3,0,6,2] [13] [] t200740 = true := by
  decide +kernel
def t200739 : CertTree := (.conflictDup 4 6 8 11)
theorem t200739_ok : checkTreeNode 12 85 14 [4,1,0,11,9,12,7,3,13,6,2] [] [] t200739 = true := by
  decide +kernel
def t200738 : CertTree := (.advance 1 3 t207604)
theorem t200738_ok : checkTreeNode 12 85 14 [4,1,13,11,9,12,7,3,0,6,2] [] [] t200738 = true := by
  dsimp only [t200738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207604_ok]
  decide +kernel
def t200737 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200737_ok : checkTreeNode 12 85 14 [4,1,0,11,9,12,7,3,0,6,2] [13] [] t200737 = true := by
  decide +kernel
def t200736 : CertTree := (.conflictDup 5 7 8 10)
theorem t200736_ok : checkTreeNode 12 85 14 [4,1,0,9,11,12,7,3,13,6,2] [] [] t200736 = true := by
  decide +kernel
def t200735 : CertTree := (.conflictDup 2 4 5 8)
theorem t200735_ok : checkTreeNode 12 85 14 [4,1,13,9,11,12,7,3,0,6,2] [] [] t200735 = true := by
  decide +kernel
def t200734 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200734_ok : checkTreeNode 12 85 14 [4,1,0,9,11,12,7,3,0,6,2] [13] [] t200734 = true := by
  decide +kernel
def t185605 : CertTree := (.branch false t201185 [(2,t201186),(5,t201187)])
theorem t185605_ok : checkTreeNode 12 85 13 [2,4,0,10,1,0,7,12,9,5,3] [] [] t185605 = true := by
  dsimp only [t185605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201185_ok,t201186_ok,t201187_ok]
  decide +kernel
def t185604 : CertTree := (.advance 4 6 t201184)
theorem t185604_ok : checkTreeNode 12 85 13 [2,4,0,10,1,12,7,0,9,5,3] [] [] t185604 = true := by
  dsimp only [t185604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201184_ok]
  decide +kernel
def t185603 : CertTree := (.dual 5 [(1,p 0x2e420e3c73143188)] [])
theorem t185603_ok : checkTreeNode 12 85 13 [2,4,12,10,1,0,7,0,9,5,3] [] [] t185603 = true := by
  decide +kernel
def t185602 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185602_ok : checkTreeNode 12 85 13 [2,4,0,10,1,0,7,0,9,5,3] [12] [] t185602 = true := by
  decide +kernel
def t185601 : CertTree := (.branch false t201181 [(2,t201182),(5,t201183)])
theorem t185601_ok : checkTreeNode 12 85 13 [2,4,0,11,1,0,7,9,10,5,3] [] [] t185601 = true := by
  dsimp only [t185601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201181_ok,t201182_ok,t201183_ok]
  decide +kernel
def t185600 : CertTree := (.conflictDup 5 7 8 10)
theorem t185600_ok : checkTreeNode 12 85 13 [2,4,0,0,1,10,7,9,12,5,3] [] [] t185600 = true := by
  decide +kernel
def t185599 : CertTree := (.advance 3 5 t201180)
theorem t185599_ok : checkTreeNode 12 85 13 [2,4,0,12,1,10,7,9,0,5,3] [] [] t185599 = true := by
  dsimp only [t185599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201180_ok]
  decide +kernel
def t185598 : CertTree := (.conflictDup 1 3 6 8)
theorem t185598_ok : checkTreeNode 12 85 13 [2,4,12,0,1,10,7,9,0,5,3] [] [] t185598 = true := by
  decide +kernel
def t185597 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185597_ok : checkTreeNode 12 85 13 [2,4,0,0,1,10,7,9,0,5,3] [12] [] t185597 = true := by
  decide +kernel
def t185596 : CertTree := (.branch false t201177 [(2,t201178),(5,t201179)])
theorem t185596_ok : checkTreeNode 12 85 13 [2,4,0,10,1,0,7,9,12,5,3] [] [] t185596 = true := by
  dsimp only [t185596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201177_ok,t201178_ok,t201179_ok]
  decide +kernel
def t185595 : CertTree := (.advance 4 6 t201176)
theorem t185595_ok : checkTreeNode 12 85 13 [2,4,0,10,1,12,7,9,0,5,3] [] [] t185595 = true := by
  dsimp only [t185595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201176_ok]
  decide +kernel
def t185594 : CertTree := (.conflictDup 1 3 6 8)
theorem t185594_ok : checkTreeNode 12 85 13 [2,4,12,10,1,0,7,9,0,5,3] [] [] t185594 = true := by
  decide +kernel
def t185593 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t185593_ok : checkTreeNode 12 85 13 [2,4,0,10,1,0,7,9,0,5,3] [12] [] t185593 = true := by
  decide +kernel
def t185592 : CertTree := (.conflictDup 4 7 8 10)
theorem t185592_ok : checkTreeNode 12 85 13 [2,4,0,0,1,9,7,11,12,5,3] [] [] t185592 = true := by
  decide +kernel
def t185591 : CertTree := (.advance 3 5 t201175)
theorem t185591_ok : checkTreeNode 12 85 13 [2,4,0,12,1,9,7,11,0,5,3] [] [] t185591 = true := by
  dsimp only [t185591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201175_ok]
  decide +kernel
def t185590 : CertTree := (.conflictDup 0 3 6 8)
theorem t185590_ok : checkTreeNode 12 85 13 [2,4,12,0,1,9,7,11,0,5,3] [] [] t185590 = true := by
  decide +kernel
def t185589 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185589_ok : checkTreeNode 12 85 13 [2,4,0,0,1,9,7,11,0,5,3] [12] [] t185589 = true := by
  decide +kernel
def t185588 : CertTree := (.conflictDup 6 8 8 11)
theorem t185588_ok : checkTreeNode 12 85 13 [2,4,0,9,1,0,7,12,11,5,3] [] [] t185588 = true := by
  decide +kernel
def t185587 : CertTree := (.conflictDup 5 7 8 11)
theorem t185587_ok : checkTreeNode 12 85 13 [2,4,0,9,1,12,7,0,11,5,3] [] [] t185587 = true := by
  decide +kernel
def t185586 : CertTree := (.conflictDup 1 3 8 10)
theorem t185586_ok : checkTreeNode 12 85 13 [2,4,12,9,1,0,7,0,11,5,3] [] [] t185586 = true := by
  decide +kernel
def t185585 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185585_ok : checkTreeNode 12 85 13 [2,4,0,9,1,0,7,0,11,5,3] [12] [] t185585 = true := by
  decide +kernel
def t185584 : CertTree := (.branch false t201172 [(2,t201173),(5,t201174)])
theorem t185584_ok : checkTreeNode 12 85 13 [2,4,0,9,1,0,7,11,12,5,3] [] [] t185584 = true := by
  dsimp only [t185584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201172_ok,t201173_ok,t201174_ok]
  decide +kernel
def t185583 : CertTree := (.advance 4 6 t201171)
theorem t185583_ok : checkTreeNode 12 85 13 [2,4,0,9,1,12,7,11,0,5,3] [] [] t185583 = true := by
  dsimp only [t185583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201171_ok]
  decide +kernel
def t185582 : CertTree := (.conflictDup 0 3 6 8)
theorem t185582_ok : checkTreeNode 12 85 13 [2,4,12,9,1,0,7,11,0,5,3] [] [] t185582 = true := by
  decide +kernel
def t185581 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t185581_ok : checkTreeNode 12 85 13 [2,4,0,9,1,0,7,11,0,5,3] [12] [] t185581 = true := by
  decide +kernel
def t185580 : CertTree := (.conflictDup 5 7 8 11)
theorem t185580_ok : checkTreeNode 12 85 13 [2,4,9,0,1,12,7,10,11,5,3] [] [] t185580 = true := by
  decide +kernel
def t185579 : CertTree := (.conflictDup 1 5 7 10)
theorem t185579_ok : checkTreeNode 12 85 13 [2,4,9,12,1,0,7,10,11,5,3] [] [] t185579 = true := by
  decide +kernel
def t185578 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t185578_ok : checkTreeNode 12 85 13 [2,4,9,0,1,0,7,10,11,5,3] [12] [] t185578 = true := by
  decide +kernel
def t185577 : CertTree := (.advance 0 3 t201170)
theorem t185577_ok : checkTreeNode 12 85 13 [2,4,7,0,1,0,10,9,12,5,3] [] [] t185577 = true := by
  dsimp only [t185577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201170_ok]
  decide +kernel
def t185576 : CertTree := (.conflictDup 0 3 4 6)
theorem t185576_ok : checkTreeNode 12 85 13 [2,4,7,0,1,12,10,9,0,5,3] [] [] t185576 = true := by
  decide +kernel
def t185575 : CertTree := (.conflictDup 2 4 6 8)
theorem t185575_ok : checkTreeNode 12 85 13 [2,4,7,12,1,0,10,9,0,5,3] [] [] t185575 = true := by
  decide +kernel
def t185574 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t185574_ok : checkTreeNode 12 85 13 [2,4,7,0,1,0,10,9,0,5,3] [12] [] t185574 = true := by
  decide +kernel
def t185573 : CertTree := (.advance 0 3 t201169)
theorem t185573_ok : checkTreeNode 12 85 13 [2,4,7,0,1,0,9,10,12,5,3] [] [] t185573 = true := by
  dsimp only [t185573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201169_ok]
  decide +kernel
def t185572 : CertTree := (.conflictDup 0 3 4 6)
theorem t185572_ok : checkTreeNode 12 85 13 [2,4,7,0,1,12,9,10,0,5,3] [] [] t185572 = true := by
  decide +kernel
def t185571 : CertTree := (.conflictDup 2 4 6 8)
theorem t185571_ok : checkTreeNode 12 85 13 [2,4,7,12,1,0,9,10,0,5,3] [] [] t185571 = true := by
  decide +kernel
def t185570 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t185570_ok : checkTreeNode 12 85 13 [2,4,7,0,1,0,9,10,0,5,3] [12] [] t185570 = true := by
  decide +kernel
def t184714 : CertTree := (.conflictDup 4 6 8 11)
theorem t184714_ok : checkTreeNode 12 85 13 [4,1,0,0,11,9,7,3,12,6,2] [] [] t184714 = true := by
  decide +kernel
def t184713 : CertTree := (.branch false t200743 [(2,t200744),(8,t200745)])
theorem t184713_ok : checkTreeNode 12 85 13 [4,1,0,12,11,9,7,3,0,6,2] [] [] t184713 = true := by
  dsimp only [t184713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200743_ok,t200744_ok,t200745_ok]
  decide +kernel
def t184712 : CertTree := (.dual 10 [(1,p 0x172d2816938949868a41852082102),(2,p 0x2108)] [])
theorem t184712_ok : checkTreeNode 12 85 13 [4,1,12,0,11,9,7,3,0,6,2] [] [] t184712 = true := by
  decide +kernel
def t184711 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184711_ok : checkTreeNode 12 85 13 [4,1,0,0,11,9,7,3,0,6,2] [12] [] t184711 = true := by
  decide +kernel
def t184710 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184710_ok : checkTreeNode 12 85 13 [4,1,0,11,0,9,7,3,12,6,2] [] [] t184710 = true := by
  decide +kernel
def t184709 : CertTree := (.branch false t200740 [(2,t200741),(8,t200742)])
theorem t184709_ok : checkTreeNode 12 85 13 [4,1,0,11,12,9,7,3,0,6,2] [] [] t184709 = true := by
  dsimp only [t184709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200740_ok,t200741_ok,t200742_ok]
  decide +kernel
def t184708 : CertTree := (.dual 10003 [(1429,p 0x2e5a5025271a2948),(5714,p 0x294a)] [])
theorem t184708_ok : checkTreeNode 12 85 13 [4,1,12,11,0,9,7,3,0,6,2] [] [] t184708 = true := by
  decide +kernel
def t184707 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t184707_ok : checkTreeNode 12 85 13 [4,1,0,11,0,9,7,3,0,6,2] [12] [] t184707 = true := by
  decide +kernel
def t184706 : CertTree := (.conflictDup 4 6 8 11)
theorem t184706_ok : checkTreeNode 12 85 13 [4,1,0,0,9,11,7,3,12,6,2] [] [] t184706 = true := by
  decide +kernel
def t184705 : CertTree := (.conflictDup 3 5 5 8)
theorem t184705_ok : checkTreeNode 12 85 13 [4,1,0,12,9,11,7,3,0,6,2] [] [] t184705 = true := by
  decide +kernel
def t184704 : CertTree := (.dual 10 [(1,p 0x172d2816938949868a41852082102),(2,p 0x2108)] [])
theorem t184704_ok : checkTreeNode 12 85 13 [4,1,12,0,9,11,7,3,0,6,2] [] [] t184704 = true := by
  decide +kernel
def t184703 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184703_ok : checkTreeNode 12 85 13 [4,1,0,0,9,11,7,3,0,6,2] [12] [] t184703 = true := by
  decide +kernel
def t184702 : CertTree := (.conflictDup 3 5 8 11)
theorem t184702_ok : checkTreeNode 12 85 13 [4,1,0,11,9,0,7,3,12,6,2] [] [] t184702 = true := by
  decide +kernel
def t184701 : CertTree := (.branch false t200737 [(2,t200738),(8,t200739)])
theorem t184701_ok : checkTreeNode 12 85 13 [4,1,0,11,9,12,7,3,0,6,2] [] [] t184701 = true := by
  dsimp only [t184701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200737_ok,t200738_ok,t200739_ok]
  decide +kernel
def t184700 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143188),(2,p 0x318c)] [])
theorem t184700_ok : checkTreeNode 12 85 13 [4,1,12,11,9,0,7,3,0,6,2] [] [] t184700 = true := by
  decide +kernel
def t184699 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t184699_ok : checkTreeNode 12 85 13 [4,1,0,11,9,0,7,3,0,6,2] [12] [] t184699 = true := by
  decide +kernel
def t184698 : CertTree := (.conflictDup 5 7 8 10)
theorem t184698_ok : checkTreeNode 12 85 13 [4,1,0,9,0,11,7,3,12,6,2] [] [] t184698 = true := by
  decide +kernel
def t184697 : CertTree := (.conflictDup 3 5 5 8)
theorem t184697_ok : checkTreeNode 12 85 13 [4,1,0,9,12,11,7,3,0,6,2] [] [] t184697 = true := by
  decide +kernel
def t184696 : CertTree := (.conflictDup 2 4 5 8)
theorem t184696_ok : checkTreeNode 12 85 13 [4,1,12,9,0,11,7,3,0,6,2] [] [] t184696 = true := by
  decide +kernel
def t184695 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t184695_ok : checkTreeNode 12 85 13 [4,1,0,9,0,11,7,3,0,6,2] [12] [] t184695 = true := by
  decide +kernel
def t184694 : CertTree := (.conflictDup 3 5 8 11)
theorem t184694_ok : checkTreeNode 12 85 13 [4,1,0,9,11,0,7,3,12,6,2] [] [] t184694 = true := by
  decide +kernel
def t184693 : CertTree := (.branch false t200734 [(2,t200735),(8,t200736)])
theorem t184693_ok : checkTreeNode 12 85 13 [4,1,0,9,11,12,7,3,0,6,2] [] [] t184693 = true := by
  dsimp only [t184693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200734_ok,t200735_ok,t200736_ok]
  decide +kernel
def t184692 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143188),(2,p 0x318c)] [])
theorem t184692_ok : checkTreeNode 12 85 13 [4,1,12,9,11,0,7,3,0,6,2] [] [] t184692 = true := by
  decide +kernel
def t184691 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t184691_ok : checkTreeNode 12 85 13 [4,1,0,9,11,0,7,3,0,6,2] [12] [] t184691 = true := by
  decide +kernel
def t156807 : CertTree := (.branch false t185602 [(2,t185603),(5,t185604),(7,t185605)])
theorem t156807_ok : checkTreeNode 12 85 12 [2,4,0,10,1,0,7,0,9,5,3] [] [] t156807 = true := by
  dsimp only [t156807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185602_ok,t185603_ok,t185604_ok,t185605_ok]
  decide +kernel
def t156806 : CertTree := (.conflictDup 5 7 8 11)
theorem t156806_ok : checkTreeNode 12 85 12 [2,4,0,0,1,11,7,9,10,5,3] [] [] t156806 = true := by
  decide +kernel
def t156805 : CertTree := (.advance 3 5 t185601)
theorem t156805_ok : checkTreeNode 12 85 12 [2,4,0,11,1,0,7,9,10,5,3] [] [] t156805 = true := by
  dsimp only [t156805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185601_ok]
  decide +kernel
def t156804 : CertTree := (.conflictDup 1 3 8 10)
theorem t156804_ok : checkTreeNode 12 85 12 [2,4,11,0,1,0,7,9,10,5,3] [] [] t156804 = true := by
  decide +kernel
def t156803 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t156803_ok : checkTreeNode 12 85 12 [2,4,0,0,1,0,7,9,10,5,3] [11] [] t156803 = true := by
  decide +kernel
def t156802 : CertTree := (.branch false t185597 [(2,t185598),(3,t185599),(8,t185600)])
theorem t156802_ok : checkTreeNode 12 85 12 [2,4,0,0,1,10,7,9,0,5,3] [] [] t156802 = true := by
  dsimp only [t156802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185597_ok,t185598_ok,t185599_ok,t185600_ok]
  decide +kernel
def t156801 : CertTree := (.branch false t185593 [(2,t185594),(5,t185595),(8,t185596)])
theorem t156801_ok : checkTreeNode 12 85 12 [2,4,0,10,1,0,7,9,0,5,3] [] [] t156801 = true := by
  dsimp only [t156801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185593_ok,t185594_ok,t185595_ok,t185596_ok]
  decide +kernel
def t156800 : CertTree := (.conflictDup 5 7 8 10)
theorem t156800_ok : checkTreeNode 12 85 12 [2,4,0,0,1,9,7,0,11,5,3] [] [] t156800 = true := by
  decide +kernel
def t156799 : CertTree := (.branch false t185589 [(2,t185590),(3,t185591),(8,t185592)])
theorem t156799_ok : checkTreeNode 12 85 12 [2,4,0,0,1,9,7,11,0,5,3] [] [] t156799 = true := by
  dsimp only [t156799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185589_ok,t185590_ok,t185591_ok,t185592_ok]
  decide +kernel
def t156798 : CertTree := (.dual 10000 [(3333,p 0xba2420e1c318818c2),(3334,p 0x4210)] [])
theorem t156798_ok : checkTreeNode 12 85 12 [2,4,0,11,1,9,7,0,0,5,3] [] [] t156798 = true := by
  decide +kernel
def t156797 : CertTree := (.conflictDup 0 3 4 7)
theorem t156797_ok : checkTreeNode 12 85 12 [2,4,11,0,1,9,7,0,0,5,3] [] [] t156797 = true := by
  decide +kernel
def t156796 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t156796_ok : checkTreeNode 12 85 12 [2,4,0,0,1,9,7,0,0,5,3] [11] [] t156796 = true := by
  decide +kernel
def t156795 : CertTree := (.branch false t185585 [(2,t185586),(5,t185587),(7,t185588)])
theorem t156795_ok : checkTreeNode 12 85 12 [2,4,0,9,1,0,7,0,11,5,3] [] [] t156795 = true := by
  dsimp only [t156795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185585_ok,t185586_ok,t185587_ok,t185588_ok]
  decide +kernel
def t156794 : CertTree := (.branch false t185581 [(2,t185582),(5,t185583),(8,t185584)])
theorem t156794_ok : checkTreeNode 12 85 12 [2,4,0,9,1,0,7,11,0,5,3] [] [] t156794 = true := by
  dsimp only [t156794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185581_ok,t185582_ok,t185583_ok,t185584_ok]
  decide +kernel
def t156793 : CertTree := (.dual 10 [(1,p 0x2eb928388418420a34518828c2),(2,p 0x264210),(1,p 0x4a52)] [])
theorem t156793_ok : checkTreeNode 12 85 12 [2,4,0,9,1,11,7,0,0,5,3] [] [] t156793 = true := by
  decide +kernel
def t156792 : CertTree := (.dual 9 [(1,p 0x175ca41c89062873103186)] [])
theorem t156792_ok : checkTreeNode 12 85 12 [2,4,11,9,1,0,7,0,0,5,3] [] [] t156792 = true := by
  decide +kernel
def t156791 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t156791_ok : checkTreeNode 12 85 12 [2,4,0,9,1,0,7,0,0,5,3] [11] [] t156791 = true := by
  decide +kernel
def t156790 : CertTree := (.branch false t185578 [(3,t185579),(5,t185580)])
theorem t156790_ok : checkTreeNode 12 85 12 [2,4,9,0,1,0,7,10,11,5,3] [] [] t156790 = true := by
  dsimp only [t156790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185578_ok,t185579_ok,t185580_ok]
  decide +kernel
def t156789 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t156789_ok : checkTreeNode 12 85 12 [2,4,9,0,1,11,7,10,0,5,3] [] [] t156789 = true := by
  decide +kernel
def t156788 : CertTree := (.dual 10000 [(833,p 0x5cb4a05a4e4483143988),(417,p 0x5ca4a04a4e4483143988)] [])
theorem t156788_ok : checkTreeNode 12 85 12 [2,4,9,11,1,0,7,10,0,5,3] [] [] t156788 = true := by
  decide +kernel
def t156787 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156787_ok : checkTreeNode 12 85 12 [2,4,9,0,1,0,7,10,0,5,3] [11] [] t156787 = true := by
  decide +kernel
def t156786 : CertTree := (.branch false t185574 [(3,t185575),(5,t185576),(8,t185577)])
theorem t156786_ok : checkTreeNode 12 85 12 [2,4,7,0,1,0,10,9,0,5,3] [] [] t156786 = true := by
  dsimp only [t156786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185574_ok,t185575_ok,t185576_ok,t185577_ok]
  decide +kernel
def t156785 : CertTree := (.branch false t185570 [(3,t185571),(5,t185572),(8,t185573)])
theorem t156785_ok : checkTreeNode 12 85 12 [2,4,7,0,1,0,9,10,0,5,3] [] [] t156785 = true := by
  dsimp only [t156785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185570_ok,t185571_ok,t185572_ok,t185573_ok]
  decide +kernel
def t155348 : CertTree := (.conflictDup 5 8 8 11)
theorem t155348_ok : checkTreeNode 12 85 12 [4,1,0,0,0,9,7,3,11,6,2] [] [] t155348 = true := by
  decide +kernel
def t155347 : CertTree := (.branch false t184711 [(2,t184712),(3,t184713),(8,t184714)])
theorem t155347_ok : checkTreeNode 12 85 12 [4,1,0,0,11,9,7,3,0,6,2] [] [] t155347 = true := by
  dsimp only [t155347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184711_ok,t184712_ok,t184713_ok,t184714_ok]
  decide +kernel
def t155346 : CertTree := (.branch false t184707 [(2,t184708),(4,t184709),(8,t184710)])
theorem t155346_ok : checkTreeNode 12 85 12 [4,1,0,11,0,9,7,3,0,6,2] [] [] t155346 = true := by
  dsimp only [t155346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184707_ok,t184708_ok,t184709_ok,t184710_ok]
  decide +kernel
def t155345 : CertTree := (.conflictDup 0 3 5 7)
theorem t155345_ok : checkTreeNode 12 85 12 [4,1,11,0,0,9,7,3,0,6,2] [] [] t155345 = true := by
  decide +kernel
def t155344 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t155344_ok : checkTreeNode 12 85 12 [4,1,0,0,0,9,7,3,0,6,2] [11] [] t155344 = true := by
  decide +kernel
def t155343 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t155343_ok : checkTreeNode 12 85 12 [4,1,0,0,9,0,7,3,11,6,2] [] [] t155343 = true := by
  decide +kernel
def t155342 : CertTree := (.branch false t184703 [(2,t184704),(3,t184705),(8,t184706)])
theorem t155342_ok : checkTreeNode 12 85 12 [4,1,0,0,9,11,7,3,0,6,2] [] [] t155342 = true := by
  dsimp only [t155342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184703_ok,t184704_ok,t184705_ok,t184706_ok]
  decide +kernel
def t155341 : CertTree := (.branch false t184699 [(2,t184700),(5,t184701),(8,t184702)])
theorem t155341_ok : checkTreeNode 12 85 12 [4,1,0,11,9,0,7,3,0,6,2] [] [] t155341 = true := by
  dsimp only [t155341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184699_ok,t184700_ok,t184701_ok,t184702_ok]
  decide +kernel
def t155340 : CertTree := (.dual 2 [(1,p 0x99294063182108),(1,p 0x63182108)] [])
theorem t155340_ok : checkTreeNode 12 85 12 [4,1,11,0,9,0,7,3,0,6,2] [] [] t155340 = true := by
  decide +kernel
def t155339 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t155339_ok : checkTreeNode 12 85 12 [4,1,0,0,9,0,7,3,0,6,2] [11] [] t155339 = true := by
  decide +kernel
def t155338 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t155338_ok : checkTreeNode 12 85 12 [4,1,0,9,0,0,7,3,11,6,2] [] [] t155338 = true := by
  decide +kernel
def t155337 : CertTree := (.branch false t184695 [(2,t184696),(4,t184697),(8,t184698)])
theorem t155337_ok : checkTreeNode 12 85 12 [4,1,0,9,0,11,7,3,0,6,2] [] [] t155337 = true := by
  dsimp only [t155337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184695_ok,t184696_ok,t184697_ok,t184698_ok]
  decide +kernel
def t155336 : CertTree := (.branch false t184691 [(2,t184692),(5,t184693),(8,t184694)])
theorem t155336_ok : checkTreeNode 12 85 12 [4,1,0,9,11,0,7,3,0,6,2] [] [] t155336 = true := by
  dsimp only [t155336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184691_ok,t184692_ok,t184693_ok,t184694_ok]
  decide +kernel
def t155335 : CertTree := (.dual 8 [(1,p 0xb96940a49c89a2948),(4,p 0x1a294a)] [])
theorem t155335_ok : checkTreeNode 12 85 12 [4,1,11,9,0,0,7,3,0,6,2] [] [] t155335 = true := by
  decide +kernel
def t155334 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t155334_ok : checkTreeNode 12 85 12 [4,1,0,9,0,0,7,3,0,6,2] [11] [] t155334 = true := by
  decide +kernel
def t116815 : CertTree := (.conflictDup 6 8 8 11)
theorem t116815_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,7,10,9,5,3] [] [] t116815 = true := by
  decide +kernel
def t116814 : CertTree := (.conflictDup 5 7 8 11)
theorem t116814_ok : checkTreeNode 12 85 11 [2,4,0,0,1,10,7,0,9,5,3] [] [] t116814 = true := by
  decide +kernel
def t116813 : CertTree := (.advance 3 5 t156807)
theorem t116813_ok : checkTreeNode 12 85 11 [2,4,0,10,1,0,7,0,9,5,3] [] [] t116813 = true := by
  dsimp only [t116813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156807_ok]
  decide +kernel
def t116812 : CertTree := (.conflictDup 1 3 8 10)
theorem t116812_ok : checkTreeNode 12 85 11 [2,4,10,0,1,0,7,0,9,5,3] [] [] t116812 = true := by
  decide +kernel
def t116811 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t116811_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,7,0,9,5,3] [10] [] t116811 = true := by
  decide +kernel
def t116810 : CertTree := (.branch false t156803 [(2,t156804),(3,t156805),(5,t156806)])
theorem t116810_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,7,9,10,5,3] [] [] t116810 = true := by
  dsimp only [t116810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156803_ok,t156804_ok,t156805_ok,t156806_ok]
  decide +kernel
def t116809 : CertTree := (.advance 4 6 t156802)
theorem t116809_ok : checkTreeNode 12 85 11 [2,4,0,0,1,10,7,9,0,5,3] [] [] t116809 = true := by
  dsimp only [t116809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156802_ok]
  decide +kernel
def t116808 : CertTree := (.advance 3 5 t156801)
theorem t116808_ok : checkTreeNode 12 85 11 [2,4,0,10,1,0,7,9,0,5,3] [] [] t116808 = true := by
  dsimp only [t116808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156801_ok]
  decide +kernel
def t116807 : CertTree := (.conflictDup 0 3 6 8)
theorem t116807_ok : checkTreeNode 12 85 11 [2,4,10,0,1,0,7,9,0,5,3] [] [] t116807 = true := by
  decide +kernel
def t116806 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t116806_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,7,9,0,5,3] [10] [] t116806 = true := by
  decide +kernel
def t116805 : CertTree := (.branch false t156796 [(2,t156797),(3,t156798),(7,t156799),(8,t156800)])
theorem t116805_ok : checkTreeNode 12 85 11 [2,4,0,0,1,9,7,0,0,5,3] [] [] t116805 = true := by
  dsimp only [t116805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156796_ok,t156797_ok,t156798_ok,t156799_ok,t156800_ok]
  decide +kernel
def t116804 : CertTree := (.branch false t156791 [(2,t156792),(5,t156793),(7,t156794),(8,t156795)])
theorem t116804_ok : checkTreeNode 12 85 11 [2,4,0,9,1,0,7,0,0,5,3] [] [] t116804 = true := by
  dsimp only [t116804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156791_ok,t156792_ok,t156793_ok,t156794_ok,t156795_ok]
  decide +kernel
def t116803 : CertTree := (.conflictDup 0 3 8 10)
theorem t116803_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,7,0,10,5,3] [] [] t116803 = true := by
  decide +kernel
def t116802 : CertTree := (.branch false t156787 [(3,t156788),(5,t156789),(8,t156790)])
theorem t116802_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,7,10,0,5,3] [] [] t116802 = true := by
  dsimp only [t116802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156787_ok,t156788_ok,t156789_ok,t156790_ok]
  decide +kernel
def t116801 : CertTree := (.dual 4 [(1,p 0x1744841c2908),(1,p 0x4c84202908)] [])
theorem t116801_ok : checkTreeNode 12 85 11 [2,4,9,0,1,10,7,0,0,5,3] [] [] t116801 = true := by
  decide +kernel
def t116800 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t116800_ok : checkTreeNode 12 85 11 [2,4,9,10,1,0,7,0,0,5,3] [] [] t116800 = true := by
  decide +kernel
def t116799 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116799_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,7,0,0,5,3] [10] [] t116799 = true := by
  decide +kernel
def t116798 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t116798_ok : checkTreeNode 12 85 11 [2,4,7,0,1,0,0,9,10,5,3] [] [] t116798 = true := by
  decide +kernel
def t116797 : CertTree := (.advance 1 3 t156786)
theorem t116797_ok : checkTreeNode 12 85 11 [2,4,7,0,1,0,10,9,0,5,3] [] [] t116797 = true := by
  dsimp only [t116797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156786_ok]
  decide +kernel
def t116796 : CertTree := (.conflictDup 1 3 4 6)
theorem t116796_ok : checkTreeNode 12 85 11 [2,4,7,0,1,10,0,9,0,5,3] [] [] t116796 = true := by
  decide +kernel
def t116795 : CertTree := (.conflictDup 1 3 3 5)
theorem t116795_ok : checkTreeNode 12 85 11 [2,4,7,10,1,0,0,9,0,5,3] [] [] t116795 = true := by
  decide +kernel
def t116794 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t116794_ok : checkTreeNode 12 85 11 [2,4,7,0,1,0,0,9,0,5,3] [10] [] t116794 = true := by
  decide +kernel
def t116793 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t116793_ok : checkTreeNode 12 85 11 [2,4,7,0,1,0,9,0,10,5,3] [] [] t116793 = true := by
  decide +kernel
def t116792 : CertTree := (.advance 1 3 t156785)
theorem t116792_ok : checkTreeNode 12 85 11 [2,4,7,0,1,0,9,10,0,5,3] [] [] t116792 = true := by
  dsimp only [t116792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156785_ok]
  decide +kernel
def t116791 : CertTree := (.conflictDup 1 3 4 6)
theorem t116791_ok : checkTreeNode 12 85 11 [2,4,7,0,1,10,9,0,0,5,3] [] [] t116791 = true := by
  decide +kernel
def t116790 : CertTree := (.conflictDup 1 3 3 5)
theorem t116790_ok : checkTreeNode 12 85 11 [2,4,7,10,1,0,9,0,0,5,3] [] [] t116790 = true := by
  decide +kernel
def t116789 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116789_ok : checkTreeNode 12 85 11 [2,4,7,0,1,0,9,0,0,5,3] [10] [] t116789 = true := by
  decide +kernel
def t115221 : CertTree := (.branch false t155344 [(2,t155345),(3,t155346),(4,t155347),(8,t155348)])
theorem t115221_ok : checkTreeNode 12 85 11 [4,1,0,0,0,9,7,3,0,6,2] [] [] t115221 = true := by
  dsimp only [t115221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155344_ok,t155345_ok,t155346_ok,t155347_ok,t155348_ok]
  decide +kernel
def t115220 : CertTree := (.branch false t155339 [(2,t155340),(3,t155341),(5,t155342),(8,t155343)])
theorem t115220_ok : checkTreeNode 12 85 11 [4,1,0,0,9,0,7,3,0,6,2] [] [] t115220 = true := by
  dsimp only [t115220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155339_ok,t155340_ok,t155341_ok,t155342_ok,t155343_ok]
  decide +kernel
def t115219 : CertTree := (.branch false t155334 [(2,t155335),(4,t155336),(5,t155337),(8,t155338)])
theorem t115219_ok : checkTreeNode 12 85 11 [4,1,0,9,0,0,7,3,0,6,2] [] [] t115219 = true := by
  dsimp only [t115219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155334_ok,t155335_ok,t155336_ok,t155337_ok,t155338_ok]
  decide +kernel
def t77773 : CertTree := (.branch false t116811 [(2,t116812),(3,t116813),(5,t116814),(7,t116815)])
theorem t77773_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,7,0,9,5,3] [] [] t77773 = true := by
  dsimp only [t77773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116811_ok,t116812_ok,t116813_ok,t116814_ok,t116815_ok]
  decide +kernel
def t77772 : CertTree := (.branch false t116806 [(2,t116807),(3,t116808),(5,t116809),(8,t116810)])
theorem t77772_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,7,9,0,5,3] [] [] t77772 = true := by
  dsimp only [t77772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116806_ok,t116807_ok,t116808_ok,t116809_ok,t116810_ok]
  decide +kernel
def t77771 : CertTree := (.advance 4 6 t116805)
theorem t77771_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,7,0,0,5,3] [] [] t77771 = true := by
  dsimp only [t77771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116805_ok]
  decide +kernel
def t77770 : CertTree := (.advance 3 5 t116804)
theorem t77770_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,7,0,0,5,3] [] [] t77770 = true := by
  dsimp only [t77770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116804_ok]
  decide +kernel
def t77769 : CertTree := (.branch false t116799 [(3,t116800),(5,t116801),(7,t116802),(8,t116803)])
theorem t77769_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,7,0,0,5,3] [] [] t77769 = true := by
  dsimp only [t77769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116799_ok,t116800_ok,t116801_ok,t116802_ok,t116803_ok]
  decide +kernel
def t77768 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77768_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,7,0,0,5,3] [9] [] t77768 = true := by
  decide +kernel
def t77767 : CertTree := (.dual 2 [(1,p 0x44f3463142908)] [])
theorem t77767_ok : checkTreeNode 12 85 10 [2,4,7,0,1,0,0,0,9,5,3] [] [] t77767 = true := by
  decide +kernel
def t77766 : CertTree := (.branch false t116794 [(3,t116795),(5,t116796),(6,t116797),(8,t116798)])
theorem t77766_ok : checkTreeNode 12 85 10 [2,4,7,0,1,0,0,9,0,5,3] [] [] t77766 = true := by
  dsimp only [t77766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116794_ok,t116795_ok,t116796_ok,t116797_ok,t116798_ok]
  decide +kernel
def t77765 : CertTree := (.branch false t116789 [(3,t116790),(5,t116791),(7,t116792),(8,t116793)])
theorem t77765_ok : checkTreeNode 12 85 10 [2,4,7,0,1,0,9,0,0,5,3] [] [] t77765 = true := by
  dsimp only [t77765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116789_ok,t116790_ok,t116791_ok,t116792_ok,t116793_ok]
  decide +kernel
def t77764 : CertTree := (.dual 10000 [(3333,p 0x1744739c2108),(6667,p 0x44739c2108)] [])
theorem t77764_ok : checkTreeNode 12 85 10 [2,4,7,0,1,9,0,0,0,5,3] [] [] t77764 = true := by
  decide +kernel
def t77763 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t77763_ok : checkTreeNode 12 85 10 [2,4,7,9,1,0,0,0,0,5,3] [] [] t77763 = true := by
  decide +kernel
def t77762 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t77762_ok : checkTreeNode 12 85 10 [2,4,7,0,1,0,0,0,0,5,3] [9] [] t77762 = true := by
  decide +kernel
def t75984 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t75984_ok : checkTreeNode 12 85 10 [4,1,0,0,0,0,7,3,9,6,2] [] [] t75984 = true := by
  decide +kernel
def t75983 : CertTree := (.advance 6 8 t115221)
theorem t75983_ok : checkTreeNode 12 85 10 [4,1,0,0,0,9,7,3,0,6,2] [] [] t75983 = true := by
  dsimp only [t75983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115221_ok]
  decide +kernel
def t75982 : CertTree := (.advance 6 8 t115220)
theorem t75982_ok : checkTreeNode 12 85 10 [4,1,0,0,9,0,7,3,0,6,2] [] [] t75982 = true := by
  dsimp only [t75982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115220_ok]
  decide +kernel
def t75981 : CertTree := (.advance 6 8 t115219)
theorem t75981_ok : checkTreeNode 12 85 10 [4,1,0,9,0,0,7,3,0,6,2] [] [] t75981 = true := by
  dsimp only [t75981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115219_ok]
  decide +kernel
def t75980 : CertTree := (.conflictDup 1 3 6 8)
theorem t75980_ok : checkTreeNode 12 85 10 [4,1,9,0,0,0,7,3,0,6,2] [] [] t75980 = true := by
  decide +kernel
def t75979 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t75979_ok : checkTreeNode 12 85 10 [4,1,0,0,0,0,7,3,0,6,2] [9] [] t75979 = true := by
  decide +kernel
def t42165 : CertTree := (.branch false t77768 [(2,t77769),(3,t77770),(5,t77771),(7,t77772),(8,t77773)])
theorem t42165_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,7,0,0,5,3] [] [] t42165 = true := by
  dsimp only [t42165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77768_ok,t77769_ok,t77770_ok,t77771_ok,t77772_ok,t77773_ok]
  decide +kernel
def t42164 : CertTree := (.branch false t77762 [(3,t77763),(5,t77764),(6,t77765),(7,t77766),(8,t77767)])
theorem t42164_ok : checkTreeNode 12 85 9 [2,4,7,0,1,0,0,0,0,5,3] [] [] t42164 = true := by
  dsimp only [t42164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77762_ok,t77763_ok,t77764_ok,t77765_ok,t77766_ok,t77767_ok]
  decide +kernel
def t40984 : CertTree := (.branch false t75979 [(2,t75980),(3,t75981),(4,t75982),(5,t75983),(8,t75984)])
theorem t40984_ok : checkTreeNode 12 85 9 [4,1,0,0,0,0,7,3,0,6,2] [] [] t40984 = true := by
  dsimp only [t40984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75979_ok,t75980_ok,t75981_ok,t75982_ok,t75983_ok,t75984_ok]
  decide +kernel
def t20953 : CertTree := (.advance 9 11 t42165)
theorem t20953_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,7,0,0,5,3] [] [] t20953 = true := by
  dsimp only [t20953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42165_ok]
  decide +kernel
def t20952 : CertTree := (.conflictDup 4 6 9 11)
theorem t20952_ok : checkTreeNode 12 85 8 [2,4,0,0,1,7,0,0,0,5,3] [] [] t20952 = true := by
  decide +kernel
def t20951 : CertTree := (.conflictDup 3 5 9 11)
theorem t20951_ok : checkTreeNode 12 85 8 [2,4,0,7,1,0,0,0,0,5,3] [] [] t20951 = true := by
  decide +kernel
def t20950 : CertTree := (.advance 9 11 t42164)
theorem t20950_ok : checkTreeNode 12 85 8 [2,4,7,0,1,0,0,0,0,5,3] [] [] t20950 = true := by
  dsimp only [t20950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42164_ok]
  decide +kernel
def t20949 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t20949_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,0,0,0,5,3] [7] [] t20949 = true := by
  decide +kernel
def t20124 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t20124_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,0,3,7,6,2] [] [] t20124 = true := by
  decide +kernel
def t20123 : CertTree := (.advance 9 11 t40984)
theorem t20123_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,7,3,0,6,2] [] [] t20123 = true := by
  dsimp only [t20123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40984_ok]
  decide +kernel
end Pure12L85
