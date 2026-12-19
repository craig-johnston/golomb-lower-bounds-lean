import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210381 : CertTree := (.conflictDup 4 7 8 11)
theorem t210381_ok : checkTreeNode 12 85 17 [1,9,4,0,8,3,12,6,16,2,5] [] [] t210381 = true := by
  decide +kernel
def t210380 : CertTree := (.conflictDup 1 4 4 8)
theorem t210380_ok : checkTreeNode 12 85 17 [1,9,4,16,8,3,12,6,0,2,5] [] [] t210380 = true := by
  decide +kernel
def t210379 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210379_ok : checkTreeNode 12 85 17 [1,9,4,0,8,3,12,6,0,2,5] [16] [] t210379 = true := by
  decide +kernel
def t208795 : CertTree := (.branch false t210379 [(3,t210380),(8,t210381)])
theorem t208795_ok : checkTreeNode 12 85 16 [1,9,4,0,8,3,12,6,0,2,5] [] [] t208795 = true := by
  dsimp only [t208795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210379_ok,t210380_ok,t210381_ok]
  decide +kernel
def t203386 : CertTree := (.advance 5 7 t208795)
theorem t203386_ok : checkTreeNode 12 85 15 [1,9,4,0,8,3,12,6,0,2,5] [] [] t203386 = true := by
  dsimp only [t203386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208795_ok]
  decide +kernel
def t190722 : CertTree := (.advance 0 3 t203386)
theorem t190722_ok : checkTreeNode 12 85 14 [1,9,4,0,8,3,12,6,0,2,5] [] [] t190722 = true := by
  dsimp only [t190722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203386_ok]
  decide +kernel
def t165549 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t165549_ok : checkTreeNode 12 85 13 [1,9,0,4,0,3,11,12,6,2,5] [] [] t165549 = true := by
  decide +kernel
def t165548 : CertTree := (.dual 2 [(1,p 0x942020c6)] [])
theorem t165548_ok : checkTreeNode 12 85 13 [1,9,0,4,12,3,11,0,6,2,5] [] [] t165548 = true := by
  decide +kernel
def t165547 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t165547_ok : checkTreeNode 12 85 13 [1,9,12,4,0,3,11,0,6,2,5] [] [] t165547 = true := by
  decide +kernel
def t165546 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165546_ok : checkTreeNode 12 85 13 [1,9,0,4,0,3,11,0,6,2,5] [12] [] t165546 = true := by
  decide +kernel
def t165545 : CertTree := (.conflictDup 0 3 8 10)
theorem t165545_ok : checkTreeNode 12 85 13 [1,9,4,0,8,3,0,6,12,2,5] [] [] t165545 = true := by
  decide +kernel
def t165544 : CertTree := (.advance 1 3 t190722)
theorem t165544_ok : checkTreeNode 12 85 13 [1,9,4,0,8,3,12,6,0,2,5] [] [] t165544 = true := by
  dsimp only [t165544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190722_ok]
  decide +kernel
def t165543 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t165543_ok : checkTreeNode 12 85 13 [1,9,4,12,8,3,0,6,0,2,5] [] [] t165543 = true := by
  decide +kernel
def t165542 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165542_ok : checkTreeNode 12 85 13 [1,9,4,0,8,3,0,6,0,2,5] [12] [] t165542 = true := by
  decide +kernel
def t165541 : CertTree := (.conflictDup 1 3 8 10)
theorem t165541_ok : checkTreeNode 12 85 13 [1,10,4,0,6,3,0,8,12,2,5] [] [] t165541 = true := by
  decide +kernel
def t165540 : CertTree := (.conflictDup 0 3 5 7)
theorem t165540_ok : checkTreeNode 12 85 13 [1,10,4,0,6,3,12,8,0,2,5] [] [] t165540 = true := by
  decide +kernel
def t165539 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165539_ok : checkTreeNode 12 85 13 [1,10,4,12,6,3,0,8,0,2,5] [] [] t165539 = true := by
  decide +kernel
def t165538 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165538_ok : checkTreeNode 12 85 13 [1,10,4,0,6,3,0,8,0,2,5] [12] [] t165538 = true := by
  decide +kernel
def t129062 : CertTree := (.dual 4 [(1,p 0x111ce61a314824318818c2)] [])
theorem t129062_ok : checkTreeNode 12 85 12 [1,9,0,4,0,3,0,11,6,2,5] [] [] t129062 = true := by
  decide +kernel
def t129061 : CertTree := (.branch false t165546 [(2,t165547),(4,t165548),(7,t165549)])
theorem t129061_ok : checkTreeNode 12 85 12 [1,9,0,4,0,3,11,0,6,2,5] [] [] t129061 = true := by
  dsimp only [t129061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165546_ok,t165547_ok,t165548_ok,t165549_ok]
  decide +kernel
def t129060 : CertTree := (.dual 5 [(1,p 0xa9e39cc24318818c2),(1,p 0x113c739818c6),(1,p 0x2239ce)] [])
theorem t129060_ok : checkTreeNode 12 85 12 [1,9,0,4,11,3,0,0,6,2,5] [] [] t129060 = true := by
  decide +kernel
def t129059 : CertTree := (.dual 9 [(1,p 0x5d120e61e3148),(1,p 0x54f1ce61a3148),(2,p 0x39ce)] [])
theorem t129059_ok : checkTreeNode 12 85 12 [1,9,11,4,0,3,0,0,6,2,5] [] [] t129059 = true := by
  decide +kernel
def t129058 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t129058_ok : checkTreeNode 12 85 12 [1,9,0,4,0,3,0,0,6,2,5] [11] [] t129058 = true := by
  decide +kernel
def t129057 : CertTree := (.conflictDup 5 7 8 10)
theorem t129057_ok : checkTreeNode 12 85 12 [1,8,0,4,0,3,10,6,11,2,5] [] [] t129057 = true := by
  decide +kernel
def t129056 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t129056_ok : checkTreeNode 12 85 12 [1,8,0,4,11,3,10,6,0,2,5] [] [] t129056 = true := by
  decide +kernel
def t129055 : CertTree := (.conflictDup 1 3 5 8)
theorem t129055_ok : checkTreeNode 12 85 12 [1,8,11,4,0,3,10,6,0,2,5] [] [] t129055 = true := by
  decide +kernel
def t129054 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129054_ok : checkTreeNode 12 85 12 [1,8,0,4,0,3,10,6,0,2,5] [11] [] t129054 = true := by
  decide +kernel
def t129053 : CertTree := (.branch false t165542 [(3,t165543),(6,t165544),(8,t165545)])
theorem t129053_ok : checkTreeNode 12 85 12 [1,9,4,0,8,3,0,6,0,2,5] [] [] t129053 = true := by
  dsimp only [t129053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165542_ok,t165543_ok,t165544_ok,t165545_ok]
  decide +kernel
def t129052 : CertTree := (.branch false t165538 [(3,t165539),(6,t165540),(8,t165541)])
theorem t129052_ok : checkTreeNode 12 85 12 [1,10,4,0,6,3,0,8,0,2,5] [] [] t129052 = true := by
  dsimp only [t129052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165538_ok,t165539_ok,t165540_ok,t165541_ok]
  decide +kernel
def t91593 : CertTree := (.branch false t129058 [(2,t129059),(4,t129060),(6,t129061),(7,t129062)])
theorem t91593_ok : checkTreeNode 12 85 11 [1,9,0,4,0,3,0,0,6,2,5] [] [] t91593 = true := by
  dsimp only [t91593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129058_ok,t129059_ok,t129060_ok,t129061_ok,t129062_ok]
  decide +kernel
def t91592 : CertTree := (.dual 8 [(1,p 0x1320e61a314824418820c2),(1,p 0x2239cc34629020c6)] [])
theorem t91592_ok : checkTreeNode 12 85 11 [1,8,0,4,0,3,0,6,10,2,5] [] [] t91592 = true := by
  decide +kernel
def t91591 : CertTree := (.branch false t129054 [(2,t129055),(4,t129056),(8,t129057)])
theorem t91591_ok : checkTreeNode 12 85 11 [1,8,0,4,0,3,10,6,0,2,5] [] [] t91591 = true := by
  dsimp only [t91591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129054_ok,t129055_ok,t129056_ok,t129057_ok]
  decide +kernel
def t91590 : CertTree := (.dual 42 [(2,p 0x5cb4a0b96730839441c834618830c2),(2,p 0x2e5a5044839839ca2c418820c2),(1,p 0x172d282241cc24318818c2)] [])
theorem t91590_ok : checkTreeNode 12 85 11 [1,8,0,4,10,3,0,6,0,2,5] [] [] t91590 = true := by
  decide +kernel
def t91589 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t91589_ok : checkTreeNode 12 85 11 [1,8,10,4,0,3,0,6,0,2,5] [] [] t91589 = true := by
  decide +kernel
def t91588 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91588_ok : checkTreeNode 12 85 11 [1,8,0,4,0,3,0,6,0,2,5] [10] [] t91588 = true := by
  decide +kernel
def t91587 : CertTree := (.advance 4 6 t129053)
theorem t91587_ok : checkTreeNode 12 85 11 [1,9,4,0,8,3,0,6,0,2,5] [] [] t91587 = true := by
  dsimp only [t91587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129053_ok]
  decide +kernel
def t91586 : CertTree := (.conflictDup 1 3 8 10)
theorem t91586_ok : checkTreeNode 12 85 11 [1,8,4,0,0,3,0,6,10,2,5] [] [] t91586 = true := by
  decide +kernel
def t91585 : CertTree := (.conflictDup 0 3 5 7)
theorem t91585_ok : checkTreeNode 12 85 11 [1,8,4,0,0,3,10,6,0,2,5] [] [] t91585 = true := by
  decide +kernel
def t91584 : CertTree := (.conflictDup 0 3 4 6)
theorem t91584_ok : checkTreeNode 12 85 11 [1,8,4,0,10,3,0,6,0,2,5] [] [] t91584 = true := by
  decide +kernel
def t91583 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t91583_ok : checkTreeNode 12 85 11 [1,8,4,10,0,3,0,6,0,2,5] [] [] t91583 = true := by
  decide +kernel
def t91582 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t91582_ok : checkTreeNode 12 85 11 [1,8,4,0,0,3,0,6,0,2,5] [10] [] t91582 = true := by
  decide +kernel
def t91581 : CertTree := (.dual 10000 [(122,p 0x172ce614728f1c831a3082),(1219,p 0x1120e60e728d18830e1882),(976,p 0x1e39cc10840e1882)] [])
theorem t91581_ok : checkTreeNode 12 85 11 [1,0,4,0,6,3,0,8,10,2,5] [] [] t91581 = true := by
  decide +kernel
def t91580 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t91580_ok : checkTreeNode 12 85 11 [1,0,4,0,6,3,10,8,0,2,5] [] [] t91580 = true := by
  decide +kernel
def t91579 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t91579_ok : checkTreeNode 12 85 11 [1,0,4,10,6,3,0,8,0,2,5] [] [] t91579 = true := by
  decide +kernel
def t91578 : CertTree := (.advance 0 2 t129052)
theorem t91578_ok : checkTreeNode 12 85 11 [1,10,4,0,6,3,0,8,0,2,5] [] [] t91578 = true := by
  dsimp only [t91578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129052_ok]
  decide +kernel
def t91577 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t91577_ok : checkTreeNode 12 85 11 [1,0,4,0,6,3,0,8,0,2,5] [10] [] t91577 = true := by
  decide +kernel
def t55159 : CertTree := (.dual 10002 [(159,p 0x2e51cc4472906922082),(1111,p 0x2641cc3c62905922082),(476,p 0x2239cc34629048a1082)] [])
theorem t55159_ok : checkTreeNode 12 85 10 [1,0,0,4,0,3,0,9,6,2,5] [] [] t55159 = true := by
  decide +kernel
def t55158 : CertTree := (.dual 10000 [(862,p 0x5cb41c520c3c72906922082),(517,p 0x421034629048a1082),(1035,p 0x529448a1082)] [])
theorem t55158_ok : checkTreeNode 12 85 10 [1,0,0,4,0,3,9,0,6,2,5] [] [] t55158 = true := by
  decide +kernel
def t55157 : CertTree := (.conflictDup 3 5 8 11)
theorem t55157_ok : checkTreeNode 12 85 10 [1,0,0,4,9,3,0,0,6,2,5] [] [] t55157 = true := by
  decide +kernel
def t55156 : CertTree := (.conflictDup 2 4 8 11)
theorem t55156_ok : checkTreeNode 12 85 10 [1,0,9,4,0,3,0,0,6,2,5] [] [] t55156 = true := by
  decide +kernel
def t55155 : CertTree := (.advance 0 2 t91593)
theorem t55155_ok : checkTreeNode 12 85 10 [1,9,0,4,0,3,0,0,6,2,5] [] [] t55155 = true := by
  dsimp only [t55155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91593_ok]
  decide +kernel
def t55154 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t55154_ok : checkTreeNode 12 85 10 [1,0,0,4,0,3,0,0,6,2,5] [9] [] t55154 = true := by
  decide +kernel
def t55153 : CertTree := (.branch false t91588 [(2,t91589),(4,t91590),(6,t91591),(8,t91592)])
theorem t55153_ok : checkTreeNode 12 85 10 [1,8,0,4,0,3,0,6,0,2,5] [] [] t55153 = true := by
  dsimp only [t55153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91588_ok,t91589_ok,t91590_ok,t91591_ok,t91592_ok]
  decide +kernel
def t55152 : CertTree := (.conflictDup 4 6 8 10)
theorem t55152_ok : checkTreeNode 12 85 10 [1,0,4,0,8,3,0,6,9,2,5] [] [] t55152 = true := by
  decide +kernel
def t55151 : CertTree := (.dual 9995 [(333,p 0x5cb4a05a4e2d2616929120831e3882),(1000,p 0xb94940b14830e1882)] [])
theorem t55151_ok : checkTreeNode 12 85 10 [1,0,4,0,8,3,9,6,0,2,5] [] [] t55151 = true := by
  decide +kernel
def t55150 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t55150_ok : checkTreeNode 12 85 10 [1,0,4,9,8,3,0,6,0,2,5] [] [] t55150 = true := by
  decide +kernel
def t55149 : CertTree := (.advance 0 2 t91587)
theorem t55149_ok : checkTreeNode 12 85 10 [1,9,4,0,8,3,0,6,0,2,5] [] [] t55149 = true := by
  dsimp only [t55149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91587_ok]
  decide +kernel
def t55148 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55148_ok : checkTreeNode 12 85 10 [1,0,4,0,8,3,0,6,0,2,5] [9] [] t55148 = true := by
  decide +kernel
def t55147 : CertTree := (.branch false t91582 [(3,t91583),(4,t91584),(6,t91585),(8,t91586)])
theorem t55147_ok : checkTreeNode 12 85 10 [1,8,4,0,0,3,0,6,0,2,5] [] [] t55147 = true := by
  dsimp only [t55147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91582_ok,t91583_ok,t91584_ok,t91585_ok,t91586_ok]
  decide +kernel
def t55146 : CertTree := (.branch false t91577 [(1,t91578),(3,t91579),(6,t91580),(8,t91581)])
theorem t55146_ok : checkTreeNode 12 85 10 [1,0,4,0,6,3,0,8,0,2,5] [] [] t55146 = true := by
  dsimp only [t55146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91577_ok,t91578_ok,t91579_ok,t91580_ok,t91581_ok]
  decide +kernel
def t29480 : CertTree := (.branch false t55154 [(1,t55155),(2,t55156),(4,t55157),(6,t55158),(7,t55159)])
theorem t29480_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,0,0,6,2,5] [] [] t29480 = true := by
  dsimp only [t29480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55154_ok,t55155_ok,t55156_ok,t55157_ok,t55158_ok,t55159_ok]
  decide +kernel
def t29479 : CertTree := (.dual 10000 [(161,p 0x2e51cc4482906922082),(1291,p 0x2241cc3c62904922082),(483,p 0x2239cc34629048a1082)] [])
theorem t29479_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,0,6,8,2,5] [] [] t29479 = true := by
  decide +kernel
def t29478 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c44829079a3082),(416,p 0xb96940b49c5a4c4482905922082),(1667,p 0x38a1082)] [])
theorem t29478_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,8,6,0,2,5] [] [] t29478 = true := by
  decide +kernel
def t29477 : CertTree := (.dual 9998 [(612,p 0xb96941728e610728839069a3082),(306,p 0xb96941120e60e72873906922082),(102,p 0x2e52503c739848a1082),(919,p 0x25290a1082)] [])
theorem t29477_ok : checkTreeNode 12 85 9 [1,0,0,4,8,3,0,6,0,2,5] [] [] t29477 = true := by
  decide +kernel
def t29476 : CertTree := (.dual 10000 [(263,p 0xb96941728e62241481ca3162882),(526,p 0xb96941120e61a314814a3122082),(790,p 0xb94941120e61a314814a3122082)] [])
theorem t29476_ok : checkTreeNode 12 85 9 [1,0,8,4,0,3,0,6,0,2,5] [] [] t29476 = true := by
  decide +kernel
def t29475 : CertTree := (.advance 0 2 t55153)
theorem t29475_ok : checkTreeNode 12 85 9 [1,8,0,4,0,3,0,6,0,2,5] [] [] t29475 = true := by
  dsimp only [t29475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55153_ok]
  decide +kernel
def t29474 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t29474_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,0,6,0,2,5] [8] [] t29474 = true := by
  decide +kernel
def t29473 : CertTree := (.dual 20 [(2,p 0x5ca41c4a0c3c72906922082),(1,p 0x421034529048a1082),(1,p 0x10840529438a1082),(1,p 0x38a1082),(1,p 0xa1082)] [])
theorem t29473_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,6,0,8,2,5] [] [] t29473 = true := by
  decide +kernel
def t29472 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c44829079a3082),(416,p 0xb96940b49c5a4c4482905922082),(1667,p 0x38a1082)] [])
theorem t29472_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,6,8,0,2,5] [] [] t29472 = true := by
  decide +kernel
def t29471 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t29471_ok : checkTreeNode 12 85 9 [1,0,0,4,8,3,6,0,0,2,5] [] [] t29471 = true := by
  decide +kernel
def t29470 : CertTree := (.dual 10003 [(417,p 0xbae520e25061e394818a3122082),(139,p 0xbaa420e21061e394818a3122082),(1111,p 0x5d5210710830f18a4122082)] [])
theorem t29470_ok : checkTreeNode 12 85 9 [1,0,8,4,0,3,6,0,0,2,5] [] [] t29470 = true := by
  decide +kernel
def t29469 : CertTree := (.conflictDup 0 2 5 7)
theorem t29469_ok : checkTreeNode 12 85 9 [1,8,0,4,0,3,6,0,0,2,5] [] [] t29469 = true := by
  decide +kernel
def t29468 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t29468_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,6,0,0,2,5] [8] [] t29468 = true := by
  decide +kernel
def t29467 : CertTree := (.dual 10000 [(111,p 0x2e59cc44d1883122082),(1111,p 0x2641cc3cd1483122082),(667,p 0x88e730d14840e1882)] [])
theorem t29467_ok : checkTreeNode 12 85 9 [1,0,4,0,0,3,0,6,8,2,5] [] [] t29467 = true := by
  decide +kernel
def t29466 : CertTree := (.dual 10001 [(263,p 0xb96940b49c5a4c4511c831a3082),(395,p 0xb96940b49c524c44f1883122082),(1250,p 0x525234910830e1882)] [])
theorem t29466_ok : checkTreeNode 12 85 9 [1,0,4,0,0,3,8,6,0,2,5] [] [] t29466 = true := by
  decide +kernel
def t29465 : CertTree := (.branch false t55148 [(1,t55149),(3,t55150),(6,t55151),(8,t55152)])
theorem t29465_ok : checkTreeNode 12 85 9 [1,0,4,0,8,3,0,6,0,2,5] [] [] t29465 = true := by
  dsimp only [t29465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55148_ok,t55149_ok,t55150_ok,t55151_ok,t55152_ok]
  decide +kernel
def t29464 : CertTree := (.dual 10002 [(417,p 0xb96941320e61e314818a3122082),(416,p 0xb96941120e61e314818a3122082),(417,p 0xb96941120e61e314814a3122082),(417,p 0xb94941120e61a294814a3122082)] [])
theorem t29464_ok : checkTreeNode 12 85 9 [1,0,4,8,0,3,0,6,0,2,5] [] [] t29464 = true := by
  decide +kernel
def t29463 : CertTree := (.advance 0 2 t55147)
theorem t29463_ok : checkTreeNode 12 85 9 [1,8,4,0,0,3,0,6,0,2,5] [] [] t29463 = true := by
  dsimp only [t29463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55147_ok]
  decide +kernel
def t29462 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29462_ok : checkTreeNode 12 85 9 [1,0,4,0,0,3,0,6,0,2,5] [8] [] t29462 = true := by
  decide +kernel
def t29461 : CertTree := (.dual 9998 [(217,p 0x5d72ce614728f1c831a3082),(218,p 0x5d120e60e728d18830e1882),(217,p 0x5511ce60e728d14830e1882),(1522,p 0x54f1ce60e728b10830e1882)] [])
theorem t29461_ok : checkTreeNode 12 85 9 [1,0,4,0,6,3,0,0,8,2,5] [] [] t29461 = true := by
  decide +kernel
def t29460 : CertTree := (.advance 4 6 t55146)
theorem t29460_ok : checkTreeNode 12 85 9 [1,0,4,0,6,3,0,8,0,2,5] [] [] t29460 = true := by
  dsimp only [t29460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55146_ok]
  decide +kernel
def t29459 : CertTree := (.dual 10006 [(455,p 0xbae5a0e2d061482911c831a3082),(909,p 0x2e890838b10830e1882),(454,p 0xaa2420e10840e1882)] [])
theorem t29459_ok : checkTreeNode 12 85 9 [1,0,4,0,6,3,8,0,0,2,5] [] [] t29459 = true := by
  decide +kernel
def t29458 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t29458_ok : checkTreeNode 12 85 9 [1,0,4,8,6,3,0,0,0,2,5] [] [] t29458 = true := by
  decide +kernel
def t29457 : CertTree := (.conflictDup 0 2 4 6)
theorem t29457_ok : checkTreeNode 12 85 9 [1,8,4,0,6,3,0,0,0,2,5] [] [] t29457 = true := by
  decide +kernel
def t29456 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t29456_ok : checkTreeNode 12 85 9 [1,0,4,0,6,3,0,0,0,2,5] [8] [] t29456 = true := by
  decide +kernel
def t15012 : CertTree := (.advance 8 10 t29480)
theorem t15012_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,0,0,6,2,5] [] [] t15012 = true := by
  dsimp only [t15012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29480_ok]
  decide +kernel
def t15011 : CertTree := (.branch false t29474 [(1,t29475),(2,t29476),(4,t29477),(6,t29478),(8,t29479)])
theorem t15011_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,0,6,0,2,5] [] [] t15011 = true := by
  dsimp only [t15011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29474_ok,t29475_ok,t29476_ok,t29477_ok,t29478_ok,t29479_ok]
  decide +kernel
def t15010 : CertTree := (.branch false t29468 [(1,t29469),(2,t29470),(4,t29471),(7,t29472),(8,t29473)])
theorem t15010_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,6,0,0,2,5] [] [] t15010 = true := by
  dsimp only [t15010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29468_ok,t29469_ok,t29470_ok,t29471_ok,t29472_ok,t29473_ok]
  decide +kernel
def t15009 : CertTree := (.branch false t29462 [(1,t29463),(3,t29464),(4,t29465),(6,t29466),(8,t29467)])
theorem t15009_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,0,6,0,2,5] [] [] t15009 = true := by
  dsimp only [t15009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29462_ok,t29463_ok,t29464_ok,t29465_ok,t29466_ok,t29467_ok]
  decide +kernel
def t15008 : CertTree := (.branch false t29456 [(1,t29457),(3,t29458),(6,t29459),(7,t29460),(8,t29461)])
theorem t15008_ok : checkTreeNode 12 85 8 [1,0,4,0,6,3,0,0,0,2,5] [] [] t15008 = true := by
  dsimp only [t15008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29456_ok,t29457_ok,t29458_ok,t29459_ok,t29460_ok,t29461_ok]
  decide +kernel
def t15007 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t15007_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,0,5,7,2,6] [] [] t15007 = true := by
  decide +kernel
def t15006 : CertTree := (.dual 10002 [(268,p 0xb96940b49c5a4c4d120831a3082),(357,p 0xb96940b49c524c44d1883122082),(1295,p 0x264a5034910830e1882)] [])
theorem t15006_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,7,5,0,2,6] [] [] t15006 = true := by
  decide +kernel
def t15005 : CertTree := (.dual 9998 [(769,p 0xb96941320e610728d1883122082),(769,p 0xb96941120e610728d14830e1882),(1154,p 0xa1082)] [])
theorem t15005_ok : checkTreeNode 12 85 8 [1,0,4,0,7,3,0,5,0,2,6] [] [] t15005 = true := by
  decide +kernel
def t15004 : CertTree := (.dual 10005 [(313,p 0xb96941724e622394818a3162882),(312,p 0xb96941320e61e314814a3122082),(938,p 0xb94941120e61a314814a3122082)] [])
theorem t15004_ok : checkTreeNode 12 85 8 [1,0,4,7,0,3,0,5,0,2,6] [] [] t15004 = true := by
  decide +kernel
def t15003 : CertTree := (.conflictDup 0 2 9 11)
theorem t15003_ok : checkTreeNode 12 85 8 [1,7,4,0,0,3,0,5,0,2,6] [] [] t15003 = true := by
  decide +kernel
def t15002 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t15002_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,0,5,0,2,6] [7] [] t15002 = true := by
  decide +kernel
def t7045 : CertTree := (.advance 9 11 t15012)
theorem t7045_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,0,0,6,2,5] [] [] t7045 = true := by
  dsimp only [t7045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15012_ok]
  decide +kernel
def t7044 : CertTree := (.advance 9 11 t15011)
theorem t7044_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,0,6,0,2,5] [] [] t7044 = true := by
  dsimp only [t7044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15011_ok]
  decide +kernel
def t7043 : CertTree := (.advance 9 11 t15010)
theorem t7043_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,6,0,0,2,5] [] [] t7043 = true := by
  dsimp only [t7043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15010_ok]
  decide +kernel
def t7042 : CertTree := (.dual 10003 [(189,p 0x175d728e610728839069a3082),(849,p 0x175d120e60e72873906922082),(943,p 0x5d13c739838a1082),(566,p 0x111ce70a1082)] [])
theorem t7042_ok : checkTreeNode 12 85 7 [1,0,0,4,6,3,0,0,0,2,5] [] [] t7042 = true := by
  decide +kernel
def t7041 : CertTree := (.dual 10002 [(833,p 0x175d324e61e394818a3122082),(834,p 0xba6890730d18a4122082)] [])
theorem t7041_ok : checkTreeNode 12 85 7 [1,0,6,4,0,3,0,0,0,2,5] [] [] t7041 = true := by
  decide +kernel
def t7040 : CertTree := (.conflictDup 0 2 9 11)
theorem t7040_ok : checkTreeNode 12 85 7 [1,6,0,4,0,3,0,0,0,2,5] [] [] t7040 = true := by
  decide +kernel
def t7039 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t7039_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,0,0,0,2,5] [6] [] t7039 = true := by
  decide +kernel
def t7038 : CertTree := (.dual 10003 [(313,p 0xbae59cc4cf1c83162882),(312,p 0xbaa49cc3cd1883122082),(938,p 0x99e39cc34b10830e1882),(468,p 0x99e39cc34910830e1882)] [])
theorem t7038_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,0,6,2,5] [] [] t7038 = true := by
  decide +kernel
def t7037 : CertTree := (.advance 9 11 t15009)
theorem t7037_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,6,0,2,5] [] [] t7037 = true := by
  dsimp only [t7037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15009_ok]
  decide +kernel
def t7036 : CertTree := (.dual 10006 [(556,p 0x175cb41c5a0c44f1c831a3082),(555,p 0x1744841c420c34910830e1882),(556,p 0xba2420e34910830e1882)] [])
theorem t7036_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,6,0,0,2,5] [] [] t7036 = true := by
  decide +kernel
def t7035 : CertTree := (.advance 9 11 t15008)
theorem t7035_ok : checkTreeNode 12 85 7 [1,0,4,0,6,3,0,0,0,2,5] [] [] t7035 = true := by
  dsimp only [t7035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15008_ok]
  decide +kernel
def t7034 : CertTree := (.dual 10002 [(833,p 0x175d324e61e394818a3122082),(834,p 0xba6890730d18a4122082)] [])
theorem t7034_ok : checkTreeNode 12 85 7 [1,0,4,6,0,3,0,0,0,2,5] [] [] t7034 = true := by
  decide +kernel
def t7033 : CertTree := (.conflictDup 0 2 9 11)
theorem t7033_ok : checkTreeNode 12 85 7 [1,6,4,0,0,3,0,0,0,2,5] [] [] t7033 = true := by
  decide +kernel
def t7032 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t7032_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,0,0,2,5] [6] [] t7032 = true := by
  decide +kernel
def t7031 : CertTree := (.branch false t15002 [(1,t15003),(3,t15004),(4,t15005),(6,t15006),(8,t15007)])
theorem t7031_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,5,0,2,6] [] [] t7031 = true := by
  dsimp only [t7031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15002_ok,t15003_ok,t15004_ok,t15005_ok,t15006_ok,t15007_ok]
  decide +kernel
def t7030 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f1883162882),(1,p 0x5cb5a85ad22d682641cc3cd1483122082),(2,p 0x5cb5a85ad22d682241cc3cd1083122082),(3,p 0xb96b50b5a488e730d14840e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t7030_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,5,6,2,0] [] [] t7030 = true := by
  decide +kernel
def t7029 : CertTree := (.dual 9998 [(526,p 0x5cb5a8b96940b49c4a4c44f1883162882),(181,p 0x5cb5a8b96940b49c4a4c44b1483162882),(115,p 0x5cb5a8b96940b49c4a4c44b1483122082),(181,p 0x2e5ad45cb4a05a4e44b1483122082),(148,p 0x5cb5a84a522c910830e1882),(148,p 0xb96b50b10840e1882),(543,p 0xb96b50b10840a1082),(148,p 0x2e5ad414a50a1082)] [])
theorem t7029_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,6,5,0,2,0] [] [] t7029 = true := by
  decide +kernel
def t7028 : CertTree := (.dual 10002 [(319,p 0x5cb5a8b96941528e610728d1883162882),(426,p 0x5cb5a8b96941320e610728d1883162882),(319,p 0x5cb5a8b96941320e610728d1883122082),(532,p 0x5cb5a8a9294111ce60e1882)] [])
theorem t7028_ok : checkTreeNode 12 85 7 [1,0,4,0,6,3,0,5,0,2,0] [] [] t7028 = true := by
  decide +kernel
def t7027 : CertTree := (.dual 10000 [(60,p 0x5cb5a8b96941320e61e39481ca3162882),(181,p 0x5cb5a8b96941320e61e39481ca3122082),(964,p 0x5cb5a8b96941320e61e314814a3122082),(60,p 0x5cb5a8b94941320e61e314814a3122082),(181,p 0x5cb5a8b92941120e61e314814a3122082),(120,p 0xb96b50b4a488e730d14a4122082),(121,p 0x2e5ad425292239cc14a50e1882)] [])
theorem t7027_ok : checkTreeNode 12 85 7 [1,0,4,6,0,3,0,5,0,2,0] [] [] t7027 = true := by
  decide +kernel
def t7026 : CertTree := (.dual 5 [(1,p 0x2e5ad45ca4a0890730f34420c2104),(2,p 0x5ad6)] [])
theorem t7026_ok : checkTreeNode 12 85 7 [1,6,4,0,0,3,0,5,0,2,0] [] [] t7026 = true := by
  decide +kernel
def t7025 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e49cc44f1883162882),(1,p 0xb96b5172d282641cc3cd1483122082),(2,p 0xb96b5172d282241cc3cd1083122082),(3,p 0xb96b50b4a488e730d14840e1882),(1,p 0x172d6a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t7025_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,5,0,2,0] [6] [] t7025 = true := by
  decide +kernel
def t2726 : CertTree := (.conflictDup 5 7 9 11)
theorem t2726_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,4,0,0,2,5] [] [] t2726 = true := by
  decide +kernel
def t2725 : CertTree := (.conflictDup 5 7 8 10)
theorem t2725_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,4,0,5,2,0] [] [] t2725 = true := by
  decide +kernel
def t2724 : CertTree := (.dual 9998 [(526,p 0xb96b5172d2816938949889e6962882),(181,p 0xb96b5172d281693894988965962882),(115,p 0xb96b5172d281693894988965922082),(181,p 0x5cb5a8b96940b49c8965922082),(148,p 0xb96b5094a459248e1882),(148,p 0x5cb5a859238e1882),(543,p 0xb96b50b10840a1082),(148,p 0x2e5ad414a50a1082)] [])
theorem t2724_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,4,5,0,2,0] [] [] t2724 = true := by
  decide +kernel
def t2723 : CertTree := (.dual 9998 [(294,p 0xb96b5175cb41c520c29052279a3082),(294,p 0xb96b5175ca41c4a0c25051e69a3082),(294,p 0x2e5ad45d321071a38e1882),(294,p 0xb96b51725081a38e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t2723_ok : checkTreeNode 12 85 6 [1,0,0,0,5,3,4,0,0,2,0] [] [] t2723 = true := by
  decide +kernel
def t2722 : CertTree := (.dual 10002 [(278,p 0xb96b5175cb41c520c4472905922082),(1111,p 0xb96b51754941c420c3c72905922082),(139,p 0xb96b50a4a438a1082),(694,p 0x172d6a0a1082)] [])
theorem t2722_ok : checkTreeNode 12 85 6 [1,0,0,5,0,3,4,0,0,2,0] [] [] t2722 = true := by
  decide +kernel
def t2721 : CertTree := (.dual 10000 [(625,p 0xb96b5175cb41c5a0c44f1c83162882),(312,p 0xb96b51544841c420c34910830e1882),(938,p 0x172d6a2a421034910830e1882)] [])
theorem t2721_ok : checkTreeNode 12 85 6 [1,0,5,0,0,3,4,0,0,2,0] [] [] t2721 = true := by
  decide +kernel
def t2720 : CertTree := (.dual 5 [(1,p 0xb96b51754841c420c3cd24418818c2),(2,p 0x5ad6)] [])
theorem t2720_ok : checkTreeNode 12 85 6 [1,5,0,0,0,3,4,0,0,2,0] [] [] t2720 = true := by
  decide +kernel
def t2719 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96838941889e6962882),(1,p 0x172d6a2eb92838841879a5922082),(2,p 0x172d6a2eb90838841879a4922082),(3,p 0xb96b51744841c69638e1882),(1,p 0x172d6a10840b10840a1082),(15,p 0x5ad6)] [])
theorem t2719_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,4,0,0,2,0] [5] [] t2719 = true := by
  decide +kernel
def t2718 : CertTree := (.conflictDup 4 6 9 11)
theorem t2718_ok : checkTreeNode 12 85 6 [1,0,0,0,4,3,0,0,0,2,5] [] [] t2718 = true := by
  decide +kernel
def t2717 : CertTree := (.conflictDup 4 6 8 10)
theorem t2717_ok : checkTreeNode 12 85 6 [1,0,0,0,4,3,0,0,5,2,0] [] [] t2717 = true := by
  decide +kernel
def t2716 : CertTree := (.dual 9999 [(458,p 0xb96b5172d282e59cc2ce52269a3082),(108,p 0xb96b5172d282a41cc20e52269a3082),(377,p 0x5cb5a8b9694111ce61a58e1882),(95,p 0x172d6a1638a1082),(1226,p 0x5cb5a838a1082),(94,p 0x172d6a0a1082)] [])
theorem t2716_ok : checkTreeNode 12 85 6 [1,0,0,0,4,3,0,5,0,2,0] [] [] t2716 = true := by
  decide +kernel
def t2715 : CertTree := (.dual 9998 [(294,p 0xb96b5175cb41c520c29052279a3082),(294,p 0xb96b5175ca41c4a0c25051e69a3082),(294,p 0x2e5ad45d321071a38e1882),(294,p 0xb96b51725081a38e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t2715_ok : checkTreeNode 12 85 6 [1,0,0,0,4,3,5,0,0,2,0] [] [] t2715 = true := by
  decide +kernel
def t2714 : CertTree := (.dual 9998 [(294,p 0xb96b5175d728e614728839079a3082),(294,p 0xb96b5175d524e612728739069a3082),(294,p 0x5cb5a8ba688e730739438e1882),(294,p 0x5cb5a8ba678e730739438e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t2714_ok : checkTreeNode 12 85 6 [1,0,0,5,4,3,0,0,0,2,0] [] [] t2714 = true := by
  decide +kernel
def t2713 : CertTree := (.dual 9999 [(387,p 0xb96b5175d728e614728f1c831a3082),(458,p 0xb96b5175d120e610728d1883122082),(176,p 0xb96b5175511ce60e728b14830e1882),(71,p 0x5cb5a8aa278e730b10830e1882),(598,p 0x2e5ad45511ce70e1882)] [])
theorem t2713_ok : checkTreeNode 12 85 6 [1,0,5,0,4,3,0,0,0,2,0] [] [] t2713 = true := by
  decide +kernel
def t2712 : CertTree := (.dual 10003 [(578,p 0xb96b5175d728e614728f34618830c2),(116,p 0xb96b5175d120e610728d34618830c2),(135,p 0xb96b5175511ce60e728d1c318818c2),(134,p 0x5cb5a8ba288e730b1c318818c2),(135,p 0x5cb5a8ba278e730b1c318818c2),(154,p 0x5cb5a8a9084091c318818c2),(5126,p 0x5ad6)] [])
theorem t2712_ok : checkTreeNode 12 85 6 [1,5,0,0,4,3,0,0,0,2,0] [] [] t2712 = true := by
  decide +kernel
def t2711 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc20e51e6962882),(1,p 0x172d6a2eba641cc1ce51a5922082),(2,p 0x172d6a2eba241cc1ce51a4922082),(3,p 0xb96b5174511ce61638e1882),(1,p 0x172d6a2239ce10840a1082),(15,p 0x5ad6)] [])
theorem t2711_ok : checkTreeNode 12 85 6 [1,0,0,0,4,3,0,0,0,2,0] [5] [] t2711 = true := by
  decide +kernel
def t2710 : CertTree := (.branch false t7039 [(1,t7040),(2,t7041),(4,t7042),(6,t7043),(7,t7044),(8,t7045)])
theorem t2710_ok : checkTreeNode 12 85 6 [1,0,0,4,0,3,0,0,0,2,5] [] [] t2710 = true := by
  dsimp only [t2710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7039_ok,t7040_ok,t7041_ok,t7042_ok,t7043_ok,t7044_ok,t7045_ok]
  decide +kernel
def t2709 : CertTree := (.dual 10002 [(870,p 0xb96b50b5a4baa49cc3c72906922082),(434,p 0xb96b50b5a4ba239cc3c62904922082),(218,p 0x2e5ad42d691e39cc34629048a1082),(869,p 0x172d6a0a1082)] [])
theorem t2709_ok : checkTreeNode 12 85 6 [1,0,0,4,0,3,0,0,5,2,0] [] [] t2709 = true := by
  decide +kernel
def t2708 : CertTree := (.dual 10002 [(147,p 0xb96b5172d282e59cc44829069a3082),(147,p 0xb96b5172d282a51cc44829069a3082),(147,p 0xb96b5172d282a51cc4482906922082),(883,p 0xb96b5172d282241cc3c62904922082)] [])
theorem t2708_ok : checkTreeNode 12 85 6 [1,0,0,4,0,3,0,5,0,2,0] [] [] t2708 = true := by
  decide +kernel
def t2707 : CertTree := (.dual 10002 [(278,p 0xb96b5175cb41c520c4472905922082),(1111,p 0xb96b51754941c420c3c72905922082),(139,p 0xb96b50a4a438a1082),(694,p 0x172d6a0a1082)] [])
theorem t2707_ok : checkTreeNode 12 85 6 [1,0,0,4,0,3,5,0,0,2,0] [] [] t2707 = true := by
  decide +kernel
def t2706 : CertTree := (.dual 9998 [(294,p 0xb96b5175d728e614728839079a3082),(294,p 0xb96b5175d524e612728739069a3082),(294,p 0x5cb5a8ba688e730739438e1882),(294,p 0x5cb5a8ba678e730739438e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t2706_ok : checkTreeNode 12 85 6 [1,0,0,4,5,3,0,0,0,2,0] [] [] t2706 = true := by
  decide +kernel
def t2705 : CertTree := (.dual 10001 [(60,p 0xb96b5175d320e61e39481ca3162882),(181,p 0xb96b5175d320e61e39481ca3122082),(964,p 0xb96b5175d320e61e314814a3122082),(60,p 0xb96b51755320e61e314814a3122082),(181,p 0xb96b5174d120e61e314814a3122082),(120,p 0x5cb5a8ba288e730d14a4122082),(121,p 0x172d6a268a239cc14a50e1882)] [])
theorem t2705_ok : checkTreeNode 12 85 6 [1,0,5,4,0,3,0,0,0,2,0] [] [] t2705 = true := by
  decide +kernel
def t2704 : CertTree := (.dual 9999 [(769,p 0xb96b5175d320e61e39482c418820c2),(769,p 0xb96b5175d120e61e394824418820c2),(3847,p 0x5ad6)] [])
theorem t2704_ok : checkTreeNode 12 85 6 [1,5,0,4,0,3,0,0,0,2,0] [] [] t2704 = true := by
  decide +kernel
def t2703 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc4472906962882),(1,p 0x172d6a2eba641cc3c62905922082),(2,p 0x172d6a2eba241cc3c62904922082),(3,p 0x172d6a2e8a239cc34529038e1882),(1,p 0x172d6a2239ce14a50a1082),(15,p 0x5ad6)] [])
theorem t2703_ok : checkTreeNode 12 85 6 [1,0,0,4,0,3,0,0,0,2,0] [5] [] t2703 = true := by
  decide +kernel
def t2702 : CertTree := (.branch false t7032 [(1,t7033),(3,t7034),(4,t7035),(6,t7036),(7,t7037),(8,t7038)])
theorem t2702_ok : checkTreeNode 12 85 6 [1,0,4,0,0,3,0,0,0,2,5] [] [] t2702 = true := by
  dsimp only [t2702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7032_ok,t7033_ok,t7034_ok,t7035_ok,t7036_ok,t7037_ok,t7038_ok]
  decide +kernel
def t2701 : CertTree := (.dual 9998 [(52,p 0xb96b50b5a4bae59cc5cf1c831a3082),(156,p 0xb96b50b5a4bae59cc4cf1c831a3082),(625,p 0xb96b50b5a4ba641cc3cd1883122082),(313,p 0xb96b50b5a4ba241cc3c910830e1882),(729,p 0xb96b50b5a489e39cc34910830e1882)] [])
theorem t2701_ok : checkTreeNode 12 85 6 [1,0,4,0,0,3,0,0,5,2,0] [] [] t2701 = true := by
  decide +kernel
def t2700 : CertTree := (.branch false t7025 [(1,t7026),(3,t7027),(4,t7028),(6,t7029),(8,t7030),(10,t7031)])
theorem t2700_ok : checkTreeNode 12 85 6 [1,0,4,0,0,3,0,5,0,2,0] [] [] t2700 = true := by
  dsimp only [t2700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7025_ok,t7026_ok,t7027_ok,t7028_ok,t7029_ok,t7030_ok,t7031_ok]
  decide +kernel
def t2699 : CertTree := (.dual 10000 [(625,p 0xb96b5175cb41c5a0c44f1c83162882),(312,p 0xb96b51544841c420c34910830e1882),(938,p 0x172d6a2a421034910830e1882)] [])
theorem t2699_ok : checkTreeNode 12 85 6 [1,0,4,0,0,3,5,0,0,2,0] [] [] t2699 = true := by
  decide +kernel
def t2698 : CertTree := (.dual 9999 [(387,p 0xb96b5175d728e614728f1c831a3082),(458,p 0xb96b5175d120e610728d1883122082),(176,p 0xb96b5175511ce60e728b14830e1882),(71,p 0x5cb5a8aa278e730b10830e1882),(598,p 0x2e5ad45511ce70e1882)] [])
theorem t2698_ok : checkTreeNode 12 85 6 [1,0,4,0,5,3,0,0,0,2,0] [] [] t2698 = true := by
  decide +kernel
def t2697 : CertTree := (.dual 10001 [(60,p 0xb96b5175d320e61e39481ca3162882),(181,p 0xb96b5175d320e61e39481ca3122082),(964,p 0xb96b5175d320e61e314814a3122082),(60,p 0xb96b51755320e61e314814a3122082),(181,p 0xb96b5174d120e61e314814a3122082),(120,p 0x5cb5a8ba288e730d14a4122082),(121,p 0x172d6a268a239cc14a50e1882)] [])
theorem t2697_ok : checkTreeNode 12 85 6 [1,0,4,5,0,3,0,0,0,2,0] [] [] t2697 = true := by
  decide +kernel
def t2696 : CertTree := (.dual 8 [(1,p 0xb96b5175d120e61e68841842082102),(1,p 0x2e5ad45514473986922106),(2,p 0x5ad6)] [])
theorem t2696_ok : checkTreeNode 12 85 6 [1,5,4,0,0,3,0,0,0,2,0] [] [] t2696 = true := by
  decide +kernel
def t2695 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f1883162882),(1,p 0x172d6a2eba641cc3cd1483122082),(2,p 0x172d6a2eba241cc3cd1083122082),(3,p 0x5cb5a8ba288e730d14840e1882),(1,p 0x5cb5a888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2695_ok : checkTreeNode 12 85 6 [1,0,4,0,0,3,0,0,0,2,0] [5] [] t2695 = true := by
  decide +kernel
def t825 : CertTree := (.branch false t2719 [(1,t2720),(2,t2721),(3,t2722),(4,t2723),(7,t2724),(8,t2725),(10,t2726)])
theorem t825_ok : checkTreeNode 12 85 5 [1,0,0,0,0,3,4,0,0,2,0] [] [] t825 = true := by
  dsimp only [t825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2719_ok,t2720_ok,t2721_ok,t2722_ok,t2723_ok,t2724_ok,t2725_ok,t2726_ok]
  decide +kernel
def t824 : CertTree := (.branch false t2711 [(1,t2712),(2,t2713),(3,t2714),(6,t2715),(7,t2716),(8,t2717),(10,t2718)])
theorem t824_ok : checkTreeNode 12 85 5 [1,0,0,0,4,3,0,0,0,2,0] [] [] t824 = true := by
  dsimp only [t824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2711_ok,t2712_ok,t2713_ok,t2714_ok,t2715_ok,t2716_ok,t2717_ok,t2718_ok]
  decide +kernel
def t823 : CertTree := (.branch false t2703 [(1,t2704),(2,t2705),(4,t2706),(6,t2707),(7,t2708),(8,t2709),(10,t2710)])
theorem t823_ok : checkTreeNode 12 85 5 [1,0,0,4,0,3,0,0,0,2,0] [] [] t823 = true := by
  dsimp only [t823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2703_ok,t2704_ok,t2705_ok,t2706_ok,t2707_ok,t2708_ok,t2709_ok,t2710_ok]
  decide +kernel
def t822 : CertTree := (.branch false t2695 [(1,t2696),(3,t2697),(4,t2698),(6,t2699),(7,t2700),(8,t2701),(10,t2702)])
theorem t822_ok : checkTreeNode 12 85 5 [1,0,4,0,0,3,0,0,0,2,0] [] [] t822 = true := by
  dsimp only [t822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2695_ok,t2696_ok,t2697_ok,t2698_ok,t2699_ok,t2700_ok,t2701_ok,t2702_ok]
  decide +kernel
end Pure12L85
