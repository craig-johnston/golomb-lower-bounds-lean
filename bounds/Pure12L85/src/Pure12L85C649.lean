import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211099 : CertTree := (.conflictDup 0 3 8 11)
theorem t211099_ok : checkTreeNode 12 85 18 [2,1,17,6,8,5,10,12,9,7,4] [] [] t211099 = true := by
  decide +kernel
def t211098 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211098_ok : checkTreeNode 12 85 18 [2,1,0,6,8,5,10,12,9,7,4] [17] [] t211098 = true := by
  decide +kernel
def t210821 : CertTree := (.branch false t211098 [(2,t211099)])
theorem t210821_ok : checkTreeNode 12 85 17 [2,1,0,6,8,5,10,12,9,7,4] [] [] t210821 = true := by
  dsimp only [t210821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211098_ok,t211099_ok]
  decide +kernel
def t209955 : CertTree := (.advance 8 10 t210821)
theorem t209955_ok : checkTreeNode 12 85 16 [2,1,0,6,8,5,10,12,9,7,4] [] [] t209955 = true := by
  dsimp only [t209955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210821_ok]
  decide +kernel
def t207084 : CertTree := (.advance 5 7 t209955)
theorem t207084_ok : checkTreeNode 12 85 15 [2,1,0,6,8,5,10,12,9,7,4] [] [] t207084 = true := by
  dsimp only [t207084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209955_ok]
  decide +kernel
def t198796 : CertTree := (.conflictDup 2 4 8 10)
theorem t198796_ok : checkTreeNode 12 85 14 [2,1,13,6,10,5,9,8,12,7,4] [] [] t198796 = true := by
  decide +kernel
def t198795 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t198795_ok : checkTreeNode 12 85 14 [2,1,0,6,10,5,9,8,12,7,4] [13] [] t198795 = true := by
  decide +kernel
def t198794 : CertTree := (.advance 3 5 t207084)
theorem t198794_ok : checkTreeNode 12 85 14 [2,1,0,6,8,5,10,12,9,7,4] [] [] t198794 = true := by
  dsimp only [t198794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207084_ok]
  decide +kernel
def t180360 : CertTree := (.conflictDup 4 6 7 9)
theorem t180360_ok : checkTreeNode 12 85 13 [2,1,0,6,12,5,10,8,9,7,4] [] [] t180360 = true := by
  decide +kernel
def t180359 : CertTree := (.conflictDup 2 4 6 8)
theorem t180359_ok : checkTreeNode 12 85 13 [2,1,12,6,0,5,10,8,9,7,4] [] [] t180359 = true := by
  decide +kernel
def t180358 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180358_ok : checkTreeNode 12 85 13 [2,1,0,6,0,5,10,8,9,7,4] [12] [] t180358 = true := by
  decide +kernel
def t180357 : CertTree := (.branch false t198795 [(2,t198796)])
theorem t180357_ok : checkTreeNode 12 85 13 [2,1,0,6,10,5,9,8,12,7,4] [] [] t180357 = true := by
  dsimp only [t180357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198795_ok,t198796_ok]
  decide +kernel
def t180356 : CertTree := (.conflictDup 0 3 4 6)
theorem t180356_ok : checkTreeNode 12 85 13 [2,1,12,6,10,5,9,8,0,7,4] [] [] t180356 = true := by
  decide +kernel
def t180355 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180355_ok : checkTreeNode 12 85 13 [2,1,0,6,10,5,9,8,0,7,4] [12] [] t180355 = true := by
  decide +kernel
def t180354 : CertTree := (.conflictDup 5 7 8 10)
theorem t180354_ok : checkTreeNode 12 85 13 [2,1,0,6,9,5,12,8,10,7,4] [] [] t180354 = true := by
  decide +kernel
def t180353 : CertTree := (.conflictDup 0 4 8 11)
theorem t180353_ok : checkTreeNode 12 85 13 [2,1,12,6,9,5,0,8,10,7,4] [] [] t180353 = true := by
  decide +kernel
def t180352 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180352_ok : checkTreeNode 12 85 13 [2,1,0,6,9,5,0,8,10,7,4] [12] [] t180352 = true := by
  decide +kernel
def t180351 : CertTree := (.conflictDup 3 5 6 8)
theorem t180351_ok : checkTreeNode 12 85 13 [2,1,0,6,12,5,8,10,9,7,4] [] [] t180351 = true := by
  decide +kernel
def t180350 : CertTree := (.conflictDup 1 4 7 9)
theorem t180350_ok : checkTreeNode 12 85 13 [2,1,12,6,0,5,8,10,9,7,4] [] [] t180350 = true := by
  decide +kernel
def t180349 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180349_ok : checkTreeNode 12 85 13 [2,1,0,6,0,5,8,10,9,7,4] [12] [] t180349 = true := by
  decide +kernel
def t180348 : CertTree := (.conflictDup 4 7 8 11)
theorem t180348_ok : checkTreeNode 12 85 13 [2,1,0,6,10,5,8,9,12,7,4] [] [] t180348 = true := by
  decide +kernel
def t180347 : CertTree := (.conflictDup 1 3 5 7)
theorem t180347_ok : checkTreeNode 12 85 13 [2,1,12,6,10,5,8,9,0,7,4] [] [] t180347 = true := by
  decide +kernel
def t180346 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180346_ok : checkTreeNode 12 85 13 [2,1,0,6,10,5,8,9,0,7,4] [12] [] t180346 = true := by
  decide +kernel
def t180345 : CertTree := (.conflictDup 4 7 7 9)
theorem t180345_ok : checkTreeNode 12 85 13 [2,1,0,6,9,5,8,12,10,7,4] [] [] t180345 = true := by
  decide +kernel
def t180344 : CertTree := (.conflictDup 0 4 8 11)
theorem t180344_ok : checkTreeNode 12 85 13 [2,1,12,6,9,5,8,0,10,7,4] [] [] t180344 = true := by
  decide +kernel
def t180343 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180343_ok : checkTreeNode 12 85 13 [2,1,0,6,9,5,8,0,10,7,4] [12] [] t180343 = true := by
  decide +kernel
def t180342 : CertTree := (.conflictDup 5 8 8 11)
theorem t180342_ok : checkTreeNode 12 85 13 [2,1,0,6,9,5,8,10,12,7,4] [] [] t180342 = true := by
  decide +kernel
def t180341 : CertTree := (.conflictDup 2 4 6 8)
theorem t180341_ok : checkTreeNode 12 85 13 [2,1,12,6,9,5,8,10,0,7,4] [] [] t180341 = true := by
  decide +kernel
def t180340 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180340_ok : checkTreeNode 12 85 13 [2,1,0,6,9,5,8,10,0,7,4] [12] [] t180340 = true := by
  decide +kernel
def t180339 : CertTree := (.advance 4 6 t198794)
theorem t180339_ok : checkTreeNode 12 85 13 [2,1,0,6,8,5,10,12,9,7,4] [] [] t180339 = true := by
  dsimp only [t180339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198794_ok]
  decide +kernel
def t180338 : CertTree := (.conflictDup 0 3 5 7)
theorem t180338_ok : checkTreeNode 12 85 13 [2,1,12,6,8,5,10,0,9,7,4] [] [] t180338 = true := by
  decide +kernel
def t180337 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180337_ok : checkTreeNode 12 85 13 [2,1,0,6,8,5,10,0,9,7,4] [12] [] t180337 = true := by
  decide +kernel
def t148724 : CertTree := (.branch false t180358 [(2,t180359),(4,t180360)])
theorem t148724_ok : checkTreeNode 12 85 12 [2,1,0,6,0,5,10,8,9,7,4] [] [] t148724 = true := by
  dsimp only [t148724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180358_ok,t180359_ok,t180360_ok]
  decide +kernel
def t148723 : CertTree := (.branch false t180355 [(2,t180356),(8,t180357)])
theorem t148723_ok : checkTreeNode 12 85 12 [2,1,0,6,10,5,9,8,0,7,4] [] [] t148723 = true := by
  dsimp only [t148723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180355_ok,t180356_ok,t180357_ok]
  decide +kernel
def t148722 : CertTree := (.branch false t180352 [(2,t180353),(6,t180354)])
theorem t148722_ok : checkTreeNode 12 85 12 [2,1,0,6,9,5,0,8,10,7,4] [] [] t148722 = true := by
  dsimp only [t148722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180352_ok,t180353_ok,t180354_ok]
  decide +kernel
def t148721 : CertTree := (.branch false t180349 [(2,t180350),(4,t180351)])
theorem t148721_ok : checkTreeNode 12 85 12 [2,1,0,6,0,5,8,10,9,7,4] [] [] t148721 = true := by
  dsimp only [t148721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180349_ok,t180350_ok,t180351_ok]
  decide +kernel
def t148720 : CertTree := (.branch false t180346 [(2,t180347),(8,t180348)])
theorem t148720_ok : checkTreeNode 12 85 12 [2,1,0,6,10,5,8,9,0,7,4] [] [] t148720 = true := by
  dsimp only [t148720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180346_ok,t180347_ok,t180348_ok]
  decide +kernel
def t148719 : CertTree := (.branch false t180343 [(2,t180344),(7,t180345)])
theorem t148719_ok : checkTreeNode 12 85 12 [2,1,0,6,9,5,8,0,10,7,4] [] [] t148719 = true := by
  dsimp only [t148719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180343_ok,t180344_ok,t180345_ok]
  decide +kernel
def t148718 : CertTree := (.branch false t180340 [(2,t180341),(8,t180342)])
theorem t148718_ok : checkTreeNode 12 85 12 [2,1,0,6,9,5,8,10,0,7,4] [] [] t148718 = true := by
  dsimp only [t148718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180340_ok,t180341_ok,t180342_ok]
  decide +kernel
def t148717 : CertTree := (.branch false t180337 [(2,t180338),(7,t180339)])
theorem t148717_ok : checkTreeNode 12 85 12 [2,1,0,6,8,5,10,0,9,7,4] [] [] t148717 = true := by
  dsimp only [t148717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180337_ok,t180338_ok,t180339_ok]
  decide +kernel
def t148716 : CertTree := (.conflictDup 6 8 8 10)
theorem t148716_ok : checkTreeNode 12 85 12 [2,1,0,6,9,5,11,7,10,8,4] [] [] t148716 = true := by
  decide +kernel
def t148715 : CertTree := (.conflictDup 1 3 9 11)
theorem t148715_ok : checkTreeNode 12 85 12 [2,1,11,6,9,5,0,7,10,8,4] [] [] t148715 = true := by
  decide +kernel
def t148714 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148714_ok : checkTreeNode 12 85 12 [2,1,0,6,9,5,0,7,10,8,4] [11] [] t148714 = true := by
  decide +kernel
def t109172 : CertTree := (.conflictDup 6 8 8 11)
theorem t109172_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,10,9,8,7,4] [] [] t109172 = true := by
  decide +kernel
def t109171 : CertTree := (.conflictDup 4 6 8 10)
theorem t109171_ok : checkTreeNode 12 85 11 [2,1,0,6,10,5,0,9,8,7,4] [] [] t109171 = true := by
  decide +kernel
def t109170 : CertTree := (.conflictDup 1 3 9 11)
theorem t109170_ok : checkTreeNode 12 85 11 [2,1,10,6,0,5,0,9,8,7,4] [] [] t109170 = true := by
  decide +kernel
def t109169 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109169_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,0,9,8,7,4] [10] [] t109169 = true := by
  decide +kernel
def t109168 : CertTree := (.conflictDup 6 8 8 11)
theorem t109168_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,9,10,8,7,4] [] [] t109168 = true := by
  decide +kernel
def t109167 : CertTree := (.conflictDup 4 6 8 10)
theorem t109167_ok : checkTreeNode 12 85 11 [2,1,0,6,10,5,9,0,8,7,4] [] [] t109167 = true := by
  decide +kernel
def t109166 : CertTree := (.conflictDup 1 3 9 11)
theorem t109166_ok : checkTreeNode 12 85 11 [2,1,10,6,0,5,9,0,8,7,4] [] [] t109166 = true := by
  decide +kernel
def t109165 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109165_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,9,0,8,7,4] [10] [] t109165 = true := by
  decide +kernel
def t109164 : CertTree := (.advance 9 11 t148724)
theorem t109164_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,10,8,9,7,4] [] [] t109164 = true := by
  dsimp only [t109164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148724_ok]
  decide +kernel
def t109163 : CertTree := (.conflictDup 3 5 8 10)
theorem t109163_ok : checkTreeNode 12 85 11 [2,1,0,6,10,5,0,8,9,7,4] [] [] t109163 = true := by
  decide +kernel
def t109162 : CertTree := (.conflictDup 1 3 9 11)
theorem t109162_ok : checkTreeNode 12 85 11 [2,1,10,6,0,5,0,8,9,7,4] [] [] t109162 = true := by
  decide +kernel
def t109161 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109161_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,0,8,9,7,4] [10] [] t109161 = true := by
  decide +kernel
def t109160 : CertTree := (.conflictDup 6 8 8 10)
theorem t109160_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,9,8,10,7,4] [] [] t109160 = true := by
  decide +kernel
def t109159 : CertTree := (.advance 9 11 t148723)
theorem t109159_ok : checkTreeNode 12 85 11 [2,1,0,6,10,5,9,8,0,7,4] [] [] t109159 = true := by
  dsimp only [t109159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148723_ok]
  decide +kernel
def t109158 : CertTree := (.conflictDup 1 3 9 11)
theorem t109158_ok : checkTreeNode 12 85 11 [2,1,10,6,0,5,9,8,0,7,4] [] [] t109158 = true := by
  decide +kernel
def t109157 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109157_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,9,8,0,7,4] [10] [] t109157 = true := by
  decide +kernel
def t109156 : CertTree := (.advance 9 11 t148722)
theorem t109156_ok : checkTreeNode 12 85 11 [2,1,0,6,9,5,0,8,10,7,4] [] [] t109156 = true := by
  dsimp only [t109156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148722_ok]
  decide +kernel
def t109155 : CertTree := (.conflictDup 3 5 5 7)
theorem t109155_ok : checkTreeNode 12 85 11 [2,1,0,6,9,5,10,8,0,7,4] [] [] t109155 = true := by
  decide +kernel
def t109154 : CertTree := (.conflictDup 1 3 9 11)
theorem t109154_ok : checkTreeNode 12 85 11 [2,1,10,6,9,5,0,8,0,7,4] [] [] t109154 = true := by
  decide +kernel
def t109153 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109153_ok : checkTreeNode 12 85 11 [2,1,0,6,9,5,0,8,0,7,4] [10] [] t109153 = true := by
  decide +kernel
def t109152 : CertTree := (.advance 9 11 t148721)
theorem t109152_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,8,10,9,7,4] [] [] t109152 = true := by
  dsimp only [t109152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148721_ok]
  decide +kernel
def t109151 : CertTree := (.conflictDup 3 5 8 10)
theorem t109151_ok : checkTreeNode 12 85 11 [2,1,0,6,10,5,8,0,9,7,4] [] [] t109151 = true := by
  decide +kernel
def t109150 : CertTree := (.conflictDup 1 3 9 11)
theorem t109150_ok : checkTreeNode 12 85 11 [2,1,10,6,0,5,8,0,9,7,4] [] [] t109150 = true := by
  decide +kernel
def t109149 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109149_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,8,0,9,7,4] [10] [] t109149 = true := by
  decide +kernel
def t109148 : CertTree := (.conflictDup 6 8 8 10)
theorem t109148_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,8,9,10,7,4] [] [] t109148 = true := by
  decide +kernel
def t109147 : CertTree := (.advance 9 11 t148720)
theorem t109147_ok : checkTreeNode 12 85 11 [2,1,0,6,10,5,8,9,0,7,4] [] [] t109147 = true := by
  dsimp only [t109147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148720_ok]
  decide +kernel
def t109146 : CertTree := (.conflictDup 1 3 9 11)
theorem t109146_ok : checkTreeNode 12 85 11 [2,1,10,6,0,5,8,9,0,7,4] [] [] t109146 = true := by
  decide +kernel
def t109145 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109145_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,8,9,0,7,4] [10] [] t109145 = true := by
  decide +kernel
def t109144 : CertTree := (.advance 9 11 t148719)
theorem t109144_ok : checkTreeNode 12 85 11 [2,1,0,6,9,5,8,0,10,7,4] [] [] t109144 = true := by
  dsimp only [t109144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148719_ok]
  decide +kernel
def t109143 : CertTree := (.advance 9 11 t148718)
theorem t109143_ok : checkTreeNode 12 85 11 [2,1,0,6,9,5,8,10,0,7,4] [] [] t109143 = true := by
  dsimp only [t109143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148718_ok]
  decide +kernel
def t109142 : CertTree := (.conflictDup 1 3 9 11)
theorem t109142_ok : checkTreeNode 12 85 11 [2,1,10,6,9,5,8,0,0,7,4] [] [] t109142 = true := by
  decide +kernel
def t109141 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t109141_ok : checkTreeNode 12 85 11 [2,1,0,6,9,5,8,0,0,7,4] [10] [] t109141 = true := by
  decide +kernel
def t109140 : CertTree := (.conflictDup 3 6 7 9)
theorem t109140_ok : checkTreeNode 12 85 11 [2,1,0,6,8,5,0,10,9,7,4] [] [] t109140 = true := by
  decide +kernel
def t109139 : CertTree := (.advance 9 11 t148717)
theorem t109139_ok : checkTreeNode 12 85 11 [2,1,0,6,8,5,10,0,9,7,4] [] [] t109139 = true := by
  dsimp only [t109139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148717_ok]
  decide +kernel
def t109138 : CertTree := (.conflictDup 1 3 9 11)
theorem t109138_ok : checkTreeNode 12 85 11 [2,1,10,6,8,5,0,0,9,7,4] [] [] t109138 = true := by
  decide +kernel
def t109137 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t109137_ok : checkTreeNode 12 85 11 [2,1,0,6,8,5,0,0,9,7,4] [10] [] t109137 = true := by
  decide +kernel
def t109136 : CertTree := (.conflictDup 3 6 7 9)
theorem t109136_ok : checkTreeNode 12 85 11 [2,1,0,6,8,5,0,9,10,7,4] [] [] t109136 = true := by
  decide +kernel
def t109135 : CertTree := (.conflictDup 3 6 6 8)
theorem t109135_ok : checkTreeNode 12 85 11 [2,1,0,6,8,5,10,9,0,7,4] [] [] t109135 = true := by
  decide +kernel
def t109134 : CertTree := (.conflictDup 1 3 9 11)
theorem t109134_ok : checkTreeNode 12 85 11 [2,1,10,6,8,5,0,9,0,7,4] [] [] t109134 = true := by
  decide +kernel
def t109133 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109133_ok : checkTreeNode 12 85 11 [2,1,0,6,8,5,0,9,0,7,4] [10] [] t109133 = true := by
  decide +kernel
def t109132 : CertTree := (.conflictDup 6 8 8 11)
theorem t109132_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,10,9,7,8,4] [] [] t109132 = true := by
  decide +kernel
def t109131 : CertTree := (.conflictDup 4 6 8 10)
theorem t109131_ok : checkTreeNode 12 85 11 [2,1,0,6,10,5,0,9,7,8,4] [] [] t109131 = true := by
  decide +kernel
def t109130 : CertTree := (.conflictDup 0 4 8 11)
theorem t109130_ok : checkTreeNode 12 85 11 [2,1,10,6,0,5,0,9,7,8,4] [] [] t109130 = true := by
  decide +kernel
def t109129 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109129_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,0,9,7,8,4] [10] [] t109129 = true := by
  decide +kernel
def t109128 : CertTree := (.conflictDup 6 8 8 11)
theorem t109128_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,9,10,7,8,4] [] [] t109128 = true := by
  decide +kernel
def t109127 : CertTree := (.conflictDup 4 6 8 10)
theorem t109127_ok : checkTreeNode 12 85 11 [2,1,0,6,10,5,9,0,7,8,4] [] [] t109127 = true := by
  decide +kernel
def t109126 : CertTree := (.conflictDup 0 4 8 11)
theorem t109126_ok : checkTreeNode 12 85 11 [2,1,10,6,0,5,9,0,7,8,4] [] [] t109126 = true := by
  decide +kernel
def t109125 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109125_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,9,0,7,8,4] [10] [] t109125 = true := by
  decide +kernel
def t109124 : CertTree := (.conflictDup 5 7 7 9)
theorem t109124_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,10,8,7,9,4] [] [] t109124 = true := by
  decide +kernel
def t109123 : CertTree := (.conflictDup 3 5 8 10)
theorem t109123_ok : checkTreeNode 12 85 11 [2,1,0,6,10,5,0,8,7,9,4] [] [] t109123 = true := by
  decide +kernel
def t109122 : CertTree := (.conflictDup 0 3 9 11)
theorem t109122_ok : checkTreeNode 12 85 11 [2,1,10,6,0,5,0,8,7,9,4] [] [] t109122 = true := by
  decide +kernel
def t109121 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109121_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,0,8,7,9,4] [10] [] t109121 = true := by
  decide +kernel
def t109120 : CertTree := (.conflictDup 6 8 8 10)
theorem t109120_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,10,7,9,8,4] [] [] t109120 = true := by
  decide +kernel
def t109119 : CertTree := (.conflictDup 3 6 8 11)
theorem t109119_ok : checkTreeNode 12 85 11 [2,1,0,6,10,5,0,7,9,8,4] [] [] t109119 = true := by
  decide +kernel
def t109118 : CertTree := (.conflictDup 1 4 8 10)
theorem t109118_ok : checkTreeNode 12 85 11 [2,1,10,6,0,5,0,7,9,8,4] [] [] t109118 = true := by
  decide +kernel
def t109117 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109117_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,0,7,9,8,4] [10] [] t109117 = true := by
  decide +kernel
def t109116 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t109116_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,9,7,10,8,4] [] [] t109116 = true := by
  decide +kernel
def t109115 : CertTree := (.conflictDup 3 5 6 8)
theorem t109115_ok : checkTreeNode 12 85 11 [2,1,0,6,10,5,9,7,0,8,4] [] [] t109115 = true := by
  decide +kernel
def t109114 : CertTree := (.conflictDup 2 4 6 8)
theorem t109114_ok : checkTreeNode 12 85 11 [2,1,10,6,0,5,9,7,0,8,4] [] [] t109114 = true := by
  decide +kernel
def t109113 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109113_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,9,7,0,8,4] [10] [] t109113 = true := by
  decide +kernel
def t109112 : CertTree := (.branch false t148714 [(2,t148715),(6,t148716)])
theorem t109112_ok : checkTreeNode 12 85 11 [2,1,0,6,9,5,0,7,10,8,4] [] [] t109112 = true := by
  dsimp only [t109112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148714_ok,t148715_ok,t148716_ok]
  decide +kernel
def t109111 : CertTree := (.conflictDup 3 5 5 7)
theorem t109111_ok : checkTreeNode 12 85 11 [2,1,0,6,9,5,10,7,0,8,4] [] [] t109111 = true := by
  decide +kernel
def t109110 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t109110_ok : checkTreeNode 12 85 11 [2,1,10,6,9,5,0,7,0,8,4] [] [] t109110 = true := by
  decide +kernel
def t109109 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109109_ok : checkTreeNode 12 85 11 [2,1,0,6,9,5,0,7,0,8,4] [10] [] t109109 = true := by
  decide +kernel
def t109108 : CertTree := (.conflictDup 6 8 8 10)
theorem t109108_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,10,7,8,9,4] [] [] t109108 = true := by
  decide +kernel
def t109107 : CertTree := (.conflictDup 3 6 8 11)
theorem t109107_ok : checkTreeNode 12 85 11 [2,1,0,6,10,5,0,7,8,9,4] [] [] t109107 = true := by
  decide +kernel
def t109106 : CertTree := (.conflictDup 0 3 9 11)
theorem t109106_ok : checkTreeNode 12 85 11 [2,1,10,6,0,5,0,7,8,9,4] [] [] t109106 = true := by
  decide +kernel
def t109105 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109105_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,0,7,8,9,4] [10] [] t109105 = true := by
  decide +kernel
def t109104 : CertTree := (.conflictDup 6 8 8 10)
theorem t109104_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,7,10,8,9,4] [] [] t109104 = true := by
  decide +kernel
def t109103 : CertTree := (.conflictDup 3 6 8 11)
theorem t109103_ok : checkTreeNode 12 85 11 [2,1,0,6,10,5,7,0,8,9,4] [] [] t109103 = true := by
  decide +kernel
def t109102 : CertTree := (.conflictDup 0 3 9 11)
theorem t109102_ok : checkTreeNode 12 85 11 [2,1,10,6,0,5,7,0,8,9,4] [] [] t109102 = true := by
  decide +kernel
def t109101 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109101_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,7,0,8,9,4] [10] [] t109101 = true := by
  decide +kernel
def t109100 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t109100_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,7,8,10,9,4] [] [] t109100 = true := by
  decide +kernel
def t109099 : CertTree := (.conflictDup 4 6 6 8)
theorem t109099_ok : checkTreeNode 12 85 11 [2,1,0,6,10,5,7,8,0,9,4] [] [] t109099 = true := by
  decide +kernel
def t109098 : CertTree := (.conflictDup 0 3 9 11)
theorem t109098_ok : checkTreeNode 12 85 11 [2,1,10,6,0,5,7,8,0,9,4] [] [] t109098 = true := by
  decide +kernel
def t109097 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109097_ok : checkTreeNode 12 85 11 [2,1,0,6,0,5,7,8,0,9,4] [10] [] t109097 = true := by
  decide +kernel
def t71263 : CertTree := (.branch false t109169 [(2,t109170),(4,t109171),(6,t109172)])
theorem t71263_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,0,9,8,7,4] [] [] t71263 = true := by
  dsimp only [t71263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109169_ok,t109170_ok,t109171_ok,t109172_ok]
  decide +kernel
def t71262 : CertTree := (.branch false t109165 [(2,t109166),(4,t109167),(7,t109168)])
theorem t71262_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,9,0,8,7,4] [] [] t71262 = true := by
  dsimp only [t71262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109165_ok,t109166_ok,t109167_ok,t109168_ok]
  decide +kernel
def t71261 : CertTree := (.conflictDup 3 5 8 10)
theorem t71261_ok : checkTreeNode 12 85 10 [2,1,0,6,9,5,0,0,8,7,4] [] [] t71261 = true := by
  decide +kernel
def t71260 : CertTree := (.conflictDup 2 4 8 10)
theorem t71260_ok : checkTreeNode 12 85 10 [2,1,9,6,0,5,0,0,8,7,4] [] [] t71260 = true := by
  decide +kernel
def t71259 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t71259_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,0,0,8,7,4] [9] [] t71259 = true := by
  decide +kernel
def t71258 : CertTree := (.branch false t109161 [(2,t109162),(4,t109163),(6,t109164)])
theorem t71258_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,0,8,9,7,4] [] [] t71258 = true := by
  dsimp only [t71258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109161_ok,t109162_ok,t109163_ok,t109164_ok]
  decide +kernel
def t71257 : CertTree := (.branch false t109157 [(2,t109158),(4,t109159),(8,t109160)])
theorem t71257_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,9,8,0,7,4] [] [] t71257 = true := by
  dsimp only [t71257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109157_ok,t109158_ok,t109159_ok,t109160_ok]
  decide +kernel
def t71256 : CertTree := (.branch false t109153 [(2,t109154),(6,t109155),(8,t109156)])
theorem t71256_ok : checkTreeNode 12 85 10 [2,1,0,6,9,5,0,8,0,7,4] [] [] t71256 = true := by
  dsimp only [t71256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109153_ok,t109154_ok,t109155_ok,t109156_ok]
  decide +kernel
def t71255 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t71255_ok : checkTreeNode 12 85 10 [2,1,9,6,0,5,0,8,0,7,4] [] [] t71255 = true := by
  decide +kernel
def t71254 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71254_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,0,8,0,7,4] [9] [] t71254 = true := by
  decide +kernel
def t71253 : CertTree := (.branch false t109149 [(2,t109150),(4,t109151),(7,t109152)])
theorem t71253_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,8,0,9,7,4] [] [] t71253 = true := by
  dsimp only [t71253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109149_ok,t109150_ok,t109151_ok,t109152_ok]
  decide +kernel
def t71252 : CertTree := (.branch false t109145 [(2,t109146),(4,t109147),(8,t109148)])
theorem t71252_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,8,9,0,7,4] [] [] t71252 = true := by
  dsimp only [t71252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109145_ok,t109146_ok,t109147_ok,t109148_ok]
  decide +kernel
def t71251 : CertTree := (.branch false t109141 [(2,t109142),(7,t109143),(8,t109144)])
theorem t71251_ok : checkTreeNode 12 85 10 [2,1,0,6,9,5,8,0,0,7,4] [] [] t71251 = true := by
  dsimp only [t71251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109141_ok,t109142_ok,t109143_ok,t109144_ok]
  decide +kernel
def t71250 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t71250_ok : checkTreeNode 12 85 10 [2,1,9,6,0,5,8,0,0,7,4] [] [] t71250 = true := by
  decide +kernel
def t71249 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t71249_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,8,0,0,7,4] [9] [] t71249 = true := by
  decide +kernel
def t71248 : CertTree := (.branch false t109137 [(2,t109138),(6,t109139),(7,t109140)])
theorem t71248_ok : checkTreeNode 12 85 10 [2,1,0,6,8,5,0,0,9,7,4] [] [] t71248 = true := by
  dsimp only [t71248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109137_ok,t109138_ok,t109139_ok,t109140_ok]
  decide +kernel
def t71247 : CertTree := (.branch false t109133 [(2,t109134),(6,t109135),(8,t109136)])
theorem t71247_ok : checkTreeNode 12 85 10 [2,1,0,6,8,5,0,9,0,7,4] [] [] t71247 = true := by
  dsimp only [t71247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109133_ok,t109134_ok,t109135_ok,t109136_ok]
  decide +kernel
def t71246 : CertTree := (.conflictDup 3 5 5 7)
theorem t71246_ok : checkTreeNode 12 85 10 [2,1,0,6,8,5,9,0,0,7,4] [] [] t71246 = true := by
  decide +kernel
def t71245 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t71245_ok : checkTreeNode 12 85 10 [2,1,9,6,8,5,0,0,0,7,4] [] [] t71245 = true := by
  decide +kernel
def t71244 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t71244_ok : checkTreeNode 12 85 10 [2,1,0,6,8,5,0,0,0,7,4] [9] [] t71244 = true := by
  decide +kernel
def t71243 : CertTree := (.branch false t109129 [(2,t109130),(4,t109131),(6,t109132)])
theorem t71243_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,0,9,7,8,4] [] [] t71243 = true := by
  dsimp only [t71243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109129_ok,t109130_ok,t109131_ok,t109132_ok]
  decide +kernel
def t71242 : CertTree := (.branch false t109125 [(2,t109126),(4,t109127),(7,t109128)])
theorem t71242_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,9,0,7,8,4] [] [] t71242 = true := by
  dsimp only [t71242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109125_ok,t109126_ok,t109127_ok,t109128_ok]
  decide +kernel
def t71241 : CertTree := (.conflictDup 3 5 8 10)
theorem t71241_ok : checkTreeNode 12 85 10 [2,1,0,6,9,5,0,0,7,8,4] [] [] t71241 = true := by
  decide +kernel
def t71240 : CertTree := (.conflictDup 0 3 9 11)
theorem t71240_ok : checkTreeNode 12 85 10 [2,1,9,6,0,5,0,0,7,8,4] [] [] t71240 = true := by
  decide +kernel
def t71239 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t71239_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,0,0,7,8,4] [9] [] t71239 = true := by
  decide +kernel
def t71238 : CertTree := (.branch false t109121 [(2,t109122),(4,t109123),(6,t109124)])
theorem t71238_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,0,8,7,9,4] [] [] t71238 = true := by
  dsimp only [t71238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109121_ok,t109122_ok,t109123_ok,t109124_ok]
  decide +kernel
def t71237 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71237_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,9,8,7,0,4] [] [] t71237 = true := by
  decide +kernel
def t71236 : CertTree := (.conflictDup 3 5 7 9)
theorem t71236_ok : checkTreeNode 12 85 10 [2,1,0,6,9,5,0,8,7,0,4] [] [] t71236 = true := by
  decide +kernel
def t71235 : CertTree := (.conflictDup 2 4 7 9)
theorem t71235_ok : checkTreeNode 12 85 10 [2,1,9,6,0,5,0,8,7,0,4] [] [] t71235 = true := by
  decide +kernel
def t71234 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t71234_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,0,8,7,0,4] [9] [] t71234 = true := by
  decide +kernel
def t71233 : CertTree := (.conflictDup 5 7 9 11)
theorem t71233_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,8,0,7,9,4] [] [] t71233 = true := by
  decide +kernel
def t71232 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71232_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,8,9,7,0,4] [] [] t71232 = true := by
  decide +kernel
def t71231 : CertTree := (.dual 14 [(1,p 0xb96a4972d0714830941442083c718830c2)] [])
theorem t71231_ok : checkTreeNode 12 85 10 [2,1,0,6,9,5,8,0,7,0,4] [] [] t71231 = true := by
  decide +kernel
def t71230 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t71230_ok : checkTreeNode 12 85 10 [2,1,9,6,0,5,8,0,7,0,4] [] [] t71230 = true := by
  decide +kernel
def t71229 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t71229_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,8,0,7,0,4] [9] [] t71229 = true := by
  decide +kernel
def t71228 : CertTree := (.conflictDup 4 6 9 11)
theorem t71228_ok : checkTreeNode 12 85 10 [2,1,0,6,8,5,0,0,7,9,4] [] [] t71228 = true := by
  decide +kernel
def t71227 : CertTree := (.dual 12 [(1,p 0xb96a48b520a92730939441c834618830c2)] [])
theorem t71227_ok : checkTreeNode 12 85 10 [2,1,0,6,8,5,0,9,7,0,4] [] [] t71227 = true := by
  decide +kernel
def t71226 : CertTree := (.conflictDup 3 5 5 7)
theorem t71226_ok : checkTreeNode 12 85 10 [2,1,0,6,8,5,9,0,7,0,4] [] [] t71226 = true := by
  decide +kernel
def t71225 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t71225_ok : checkTreeNode 12 85 10 [2,1,9,6,8,5,0,0,7,0,4] [] [] t71225 = true := by
  decide +kernel
def t71224 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t71224_ok : checkTreeNode 12 85 10 [2,1,0,6,8,5,0,0,7,0,4] [9] [] t71224 = true := by
  decide +kernel
def t71223 : CertTree := (.branch false t109117 [(2,t109118),(4,t109119),(6,t109120)])
theorem t71223_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,0,7,9,8,4] [] [] t71223 = true := by
  dsimp only [t71223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109117_ok,t109118_ok,t109119_ok,t109120_ok]
  decide +kernel
def t71222 : CertTree := (.branch false t109113 [(2,t109114),(4,t109115),(8,t109116)])
theorem t71222_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,9,7,0,8,4] [] [] t71222 = true := by
  dsimp only [t71222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109113_ok,t109114_ok,t109115_ok,t109116_ok]
  decide +kernel
def t71221 : CertTree := (.branch false t109109 [(2,t109110),(6,t109111),(8,t109112)])
theorem t71221_ok : checkTreeNode 12 85 10 [2,1,0,6,9,5,0,7,0,8,4] [] [] t71221 = true := by
  dsimp only [t71221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109109_ok,t109110_ok,t109111_ok,t109112_ok]
  decide +kernel
def t71220 : CertTree := (.conflictDup 0 3 9 11)
theorem t71220_ok : checkTreeNode 12 85 10 [2,1,9,6,0,5,0,7,0,8,4] [] [] t71220 = true := by
  decide +kernel
def t71219 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71219_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,0,7,0,8,4] [9] [] t71219 = true := by
  decide +kernel
def t71218 : CertTree := (.branch false t109105 [(2,t109106),(4,t109107),(6,t109108)])
theorem t71218_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,0,7,8,9,4] [] [] t71218 = true := by
  dsimp only [t71218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109105_ok,t109106_ok,t109107_ok,t109108_ok]
  decide +kernel
def t71217 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71217_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,9,7,8,0,4] [] [] t71217 = true := by
  decide +kernel
def t71216 : CertTree := (.conflictDup 3 5 7 9)
theorem t71216_ok : checkTreeNode 12 85 10 [2,1,0,6,9,5,0,7,8,0,4] [] [] t71216 = true := by
  decide +kernel
def t71215 : CertTree := (.conflictDup 2 4 7 9)
theorem t71215_ok : checkTreeNode 12 85 10 [2,1,9,6,0,5,0,7,8,0,4] [] [] t71215 = true := by
  decide +kernel
def t71214 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t71214_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,0,7,8,0,4] [9] [] t71214 = true := by
  decide +kernel
def t71213 : CertTree := (.conflictDup 5 7 9 11)
theorem t71213_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,8,7,0,9,4] [] [] t71213 = true := by
  decide +kernel
def t71212 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71212_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,8,7,9,0,4] [] [] t71212 = true := by
  decide +kernel
def t71211 : CertTree := (.conflictDup 3 5 6 8)
theorem t71211_ok : checkTreeNode 12 85 10 [2,1,0,6,9,5,8,7,0,0,4] [] [] t71211 = true := by
  decide +kernel
def t71210 : CertTree := (.conflictDup 2 4 6 8)
theorem t71210_ok : checkTreeNode 12 85 10 [2,1,9,6,0,5,8,7,0,0,4] [] [] t71210 = true := by
  decide +kernel
def t71209 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71209_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,8,7,0,0,4] [9] [] t71209 = true := by
  decide +kernel
def t71208 : CertTree := (.branch false t109101 [(2,t109102),(4,t109103),(7,t109104)])
theorem t71208_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,7,0,8,9,4] [] [] t71208 = true := by
  dsimp only [t71208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109101_ok,t109102_ok,t109103_ok,t109104_ok]
  decide +kernel
def t71207 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t71207_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,7,9,8,0,4] [] [] t71207 = true := by
  decide +kernel
def t71206 : CertTree := (.dual 9998 [(556,p 0xb96a4972d07128309414420834618830c2),(277,p 0x5cb524b948389418420a34618830c2)] [])
theorem t71206_ok : checkTreeNode 12 85 10 [2,1,0,6,9,5,7,0,8,0,4] [] [] t71206 = true := by
  decide +kernel
def t71205 : CertTree := (.conflictDup 0 3 5 7)
theorem t71205_ok : checkTreeNode 12 85 10 [2,1,9,6,0,5,7,0,8,0,4] [] [] t71205 = true := by
  decide +kernel
def t71204 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t71204_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,7,0,8,0,4] [9] [] t71204 = true := by
  decide +kernel
def t71203 : CertTree := (.branch false t109097 [(2,t109098),(4,t109099),(8,t109100)])
theorem t71203_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,7,8,0,9,4] [] [] t71203 = true := by
  dsimp only [t71203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109097_ok,t109098_ok,t109099_ok,t109100_ok]
  decide +kernel
def t71202 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71202_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,7,8,9,0,4] [] [] t71202 = true := by
  decide +kernel
def t71201 : CertTree := (.conflictDup 3 5 6 8)
theorem t71201_ok : checkTreeNode 12 85 10 [2,1,0,6,9,5,7,8,0,0,4] [] [] t71201 = true := by
  decide +kernel
def t71200 : CertTree := (.conflictDup 2 4 6 8)
theorem t71200_ok : checkTreeNode 12 85 10 [2,1,9,6,0,5,7,8,0,0,4] [] [] t71200 = true := by
  decide +kernel
def t71199 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71199_ok : checkTreeNode 12 85 10 [2,1,0,6,0,5,7,8,0,0,4] [9] [] t71199 = true := by
  decide +kernel
def t38271 : CertTree := (.branch false t71259 [(2,t71260),(4,t71261),(6,t71262),(7,t71263)])
theorem t38271_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,0,0,8,7,4] [] [] t38271 = true := by
  dsimp only [t38271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71259_ok,t71260_ok,t71261_ok,t71262_ok,t71263_ok]
  decide +kernel
def t38270 : CertTree := (.branch false t71254 [(2,t71255),(4,t71256),(6,t71257),(8,t71258)])
theorem t38270_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,0,8,0,7,4] [] [] t38270 = true := by
  dsimp only [t38270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71254_ok,t71255_ok,t71256_ok,t71257_ok,t71258_ok]
  decide +kernel
def t38269 : CertTree := (.branch false t71249 [(2,t71250),(4,t71251),(7,t71252),(8,t71253)])
theorem t38269_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,8,0,0,7,4] [] [] t38269 = true := by
  dsimp only [t38269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71249_ok,t71250_ok,t71251_ok,t71252_ok,t71253_ok]
  decide +kernel
def t38268 : CertTree := (.branch false t71244 [(2,t71245),(6,t71246),(7,t71247),(8,t71248)])
theorem t38268_ok : checkTreeNode 12 85 9 [2,1,0,6,8,5,0,0,0,7,4] [] [] t38268 = true := by
  dsimp only [t38268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71244_ok,t71245_ok,t71246_ok,t71247_ok,t71248_ok]
  decide +kernel
def t38267 : CertTree := (.conflictDup 0 3 9 11)
theorem t38267_ok : checkTreeNode 12 85 9 [2,1,8,6,0,5,0,0,0,7,4] [] [] t38267 = true := by
  decide +kernel
def t38266 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t38266_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,0,0,0,7,4] [8] [] t38266 = true := by
  decide +kernel
def t38265 : CertTree := (.branch false t71239 [(2,t71240),(4,t71241),(6,t71242),(7,t71243)])
theorem t38265_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,0,0,7,8,4] [] [] t38265 = true := by
  dsimp only [t38265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71239_ok,t71240_ok,t71241_ok,t71242_ok,t71243_ok]
  decide +kernel
def t38264 : CertTree := (.branch false t71234 [(2,t71235),(4,t71236),(6,t71237),(9,t71238)])
theorem t38264_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,0,8,7,0,4] [] [] t38264 = true := by
  dsimp only [t38264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71234_ok,t71235_ok,t71236_ok,t71237_ok,t71238_ok]
  decide +kernel
def t38263 : CertTree := (.branch false t71229 [(2,t71230),(4,t71231),(7,t71232),(9,t71233)])
theorem t38263_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,8,0,7,0,4] [] [] t38263 = true := by
  dsimp only [t38263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71229_ok,t71230_ok,t71231_ok,t71232_ok,t71233_ok]
  decide +kernel
def t38262 : CertTree := (.branch false t71224 [(2,t71225),(6,t71226),(7,t71227),(9,t71228)])
theorem t38262_ok : checkTreeNode 12 85 9 [2,1,0,6,8,5,0,0,7,0,4] [] [] t38262 = true := by
  dsimp only [t38262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71224_ok,t71225_ok,t71226_ok,t71227_ok,t71228_ok]
  decide +kernel
def t38261 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t38261_ok : checkTreeNode 12 85 9 [2,1,8,6,0,5,0,0,7,0,4] [] [] t38261 = true := by
  decide +kernel
def t38260 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t38260_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,0,0,7,0,4] [8] [] t38260 = true := by
  decide +kernel
def t38259 : CertTree := (.branch false t71219 [(2,t71220),(4,t71221),(6,t71222),(8,t71223)])
theorem t38259_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,0,7,0,8,4] [] [] t38259 = true := by
  dsimp only [t38259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71219_ok,t71220_ok,t71221_ok,t71222_ok,t71223_ok]
  decide +kernel
def t38258 : CertTree := (.branch false t71214 [(2,t71215),(4,t71216),(6,t71217),(9,t71218)])
theorem t38258_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,0,7,8,0,4] [] [] t38258 = true := by
  dsimp only [t38258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71214_ok,t71215_ok,t71216_ok,t71217_ok,t71218_ok]
  decide +kernel
def t38257 : CertTree := (.branch false t71209 [(2,t71210),(4,t71211),(8,t71212),(9,t71213)])
theorem t38257_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,8,7,0,0,4] [] [] t38257 = true := by
  dsimp only [t38257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71209_ok,t71210_ok,t71211_ok,t71212_ok,t71213_ok]
  decide +kernel
def t38256 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t38256_ok : checkTreeNode 12 85 9 [2,1,0,6,8,5,0,7,0,0,4] [] [] t38256 = true := by
  decide +kernel
def t38255 : CertTree := (.dual 8 [(1,p 0x5d72d282241cc3462902946),(1,p 0x2e992941120e61a2948)] [])
theorem t38255_ok : checkTreeNode 12 85 9 [2,1,8,6,0,5,0,7,0,0,4] [] [] t38255 = true := by
  decide +kernel
def t38254 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t38254_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,0,7,0,0,4] [8] [] t38254 = true := by
  decide +kernel
def t38253 : CertTree := (.conflictDup 5 7 9 11)
theorem t38253_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,7,0,0,8,4] [] [] t38253 = true := by
  decide +kernel
def t38252 : CertTree := (.branch false t71204 [(2,t71205),(4,t71206),(7,t71207),(9,t71208)])
theorem t38252_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,7,0,8,0,4] [] [] t38252 = true := by
  dsimp only [t38252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71204_ok,t71205_ok,t71206_ok,t71207_ok,t71208_ok]
  decide +kernel
def t38251 : CertTree := (.branch false t71199 [(2,t71200),(4,t71201),(8,t71202),(9,t71203)])
theorem t38251_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,7,8,0,0,4] [] [] t38251 = true := by
  dsimp only [t38251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71199_ok,t71200_ok,t71201_ok,t71202_ok,t71203_ok]
  decide +kernel
def t38250 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t38250_ok : checkTreeNode 12 85 9 [2,1,0,6,8,5,7,0,0,0,4] [] [] t38250 = true := by
  decide +kernel
def t38249 : CertTree := (.dual 48 [(2,p 0x175d72d071283111ca40c51852882942),(1,p 0x5d75c941c420c3c62902946),(2,p 0x2ebae420e21061e3148),(3,p 0x175d121071a2948),(1,p 0x16a508420294a)] [])
theorem t38249_ok : checkTreeNode 12 85 9 [2,1,8,6,0,5,7,0,0,0,4] [] [] t38249 = true := by
  decide +kernel
def t38248 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t38248_ok : checkTreeNode 12 85 9 [2,1,0,6,0,5,7,0,0,0,4] [8] [] t38248 = true := by
  decide +kernel
def t38247 : CertTree := (.conflictDup 4 6 9 11)
theorem t38247_ok : checkTreeNode 12 85 9 [2,1,0,6,7,5,0,0,0,8,4] [] [] t38247 = true := by
  decide +kernel
def t38246 : CertTree := (.dual 9997 [(500,p 0x172d492eb94730939441c834618830c2),(333,p 0x172d492e992730839439c834618830c2)] [])
theorem t38246_ok : checkTreeNode 12 85 9 [2,1,0,6,7,5,0,0,8,0,4] [] [] t38246 = true := by
  decide +kernel
def t38245 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t38245_ok : checkTreeNode 12 85 9 [2,1,0,6,7,5,0,8,0,0,4] [] [] t38245 = true := by
  decide +kernel
def t38244 : CertTree := (.conflictDup 3 5 5 7)
theorem t38244_ok : checkTreeNode 12 85 9 [2,1,0,6,7,5,8,0,0,0,4] [] [] t38244 = true := by
  decide +kernel
def t38243 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c8),(1,p 0x175d74c839839ca),(2,p 0x175d744839839ca),(3,p 0xbae8a239cc),(1,p 0x2d4a2239ce)] [])
theorem t38243_ok : checkTreeNode 12 85 9 [2,1,8,6,7,5,0,0,0,0,4] [] [] t38243 = true := by
  decide +kernel
def t38242 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t38242_ok : checkTreeNode 12 85 9 [2,1,0,6,7,5,0,0,0,0,4] [8] [] t38242 = true := by
  decide +kernel
def t19133 : CertTree := (.branch false t38266 [(2,t38267),(4,t38268),(6,t38269),(7,t38270),(8,t38271)])
theorem t19133_ok : checkTreeNode 12 85 8 [2,1,0,6,0,5,0,0,0,7,4] [] [] t19133 = true := by
  dsimp only [t19133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38266_ok,t38267_ok,t38268_ok,t38269_ok,t38270_ok,t38271_ok]
  decide +kernel
def t19132 : CertTree := (.branch false t38260 [(2,t38261),(4,t38262),(6,t38263),(7,t38264),(9,t38265)])
theorem t19132_ok : checkTreeNode 12 85 8 [2,1,0,6,0,5,0,0,7,0,4] [] [] t19132 = true := by
  dsimp only [t19132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38260_ok,t38261_ok,t38262_ok,t38263_ok,t38264_ok,t38265_ok]
  decide +kernel
def t19131 : CertTree := (.branch false t38254 [(2,t38255),(4,t38256),(6,t38257),(8,t38258),(9,t38259)])
theorem t19131_ok : checkTreeNode 12 85 8 [2,1,0,6,0,5,0,7,0,0,4] [] [] t19131 = true := by
  dsimp only [t19131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38254_ok,t38255_ok,t38256_ok,t38257_ok,t38258_ok,t38259_ok]
  decide +kernel
def t19130 : CertTree := (.branch false t38248 [(2,t38249),(4,t38250),(7,t38251),(8,t38252),(9,t38253)])
theorem t19130_ok : checkTreeNode 12 85 8 [2,1,0,6,0,5,7,0,0,0,4] [] [] t19130 = true := by
  dsimp only [t19130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38248_ok,t38249_ok,t38250_ok,t38251_ok,t38252_ok,t38253_ok]
  decide +kernel
def t19129 : CertTree := (.branch false t38242 [(2,t38243),(6,t38244),(7,t38245),(8,t38246),(9,t38247)])
theorem t19129_ok : checkTreeNode 12 85 8 [2,1,0,6,7,5,0,0,0,0,4] [] [] t19129 = true := by
  dsimp only [t19129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38242_ok,t38243_ok,t38244_ok,t38245_ok,t38246_ok,t38247_ok]
  decide +kernel
def t19128 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t19128_ok : checkTreeNode 12 85 8 [2,1,7,6,0,5,0,0,0,0,4] [] [] t19128 = true := by
  decide +kernel
def t19127 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t19127_ok : checkTreeNode 12 85 8 [2,1,0,6,0,5,0,0,0,0,4] [7] [] t19127 = true := by
  decide +kernel
def t8862 : CertTree := (.branch false t19127 [(2,t19128),(4,t19129),(6,t19130),(7,t19131),(8,t19132),(9,t19133)])
theorem t8862_ok : checkTreeNode 12 85 7 [2,1,0,6,0,5,0,0,0,0,4] [] [] t8862 = true := by
  dsimp only [t8862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19127_ok,t19128_ok,t19129_ok,t19130_ok,t19131_ok,t19132_ok,t19133_ok]
  decide +kernel
end Pure12L85
