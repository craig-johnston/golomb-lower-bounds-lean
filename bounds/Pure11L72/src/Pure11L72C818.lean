import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227546 : CertTree := (.conflictDup 0 3 6 9)
theorem t227546_ok : checkTreeNode 11 72 16 [2,1,15,8,11,9,5,7,6,4] [] [] t227546 = true := by
  decide +kernel
def t227545 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227545_ok : checkTreeNode 11 72 16 [2,1,0,8,11,9,5,7,6,4] [15] [] t227545 = true := by
  decide +kernel
def t227544 : CertTree := (.conflictDup 0 4 7 9)
theorem t227544_ok : checkTreeNode 11 72 16 [2,1,11,7,9,8,5,15,6,4] [] [] t227544 = true := by
  decide +kernel
def t227543 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t227543_ok : checkTreeNode 11 72 16 [2,1,11,7,9,8,5,0,6,4] [15] [] t227543 = true := by
  decide +kernel
def t223993 : CertTree := (.conflictDup 2 4 6 9)
theorem t223993_ok : checkTreeNode 11 72 15 [2,1,14,6,9,10,8,5,7,4] [] [] t223993 = true := by
  decide +kernel
def t223992 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t223992_ok : checkTreeNode 11 72 15 [2,1,0,6,9,10,8,5,7,4] [14] [] t223992 = true := by
  decide +kernel
def t223991 : CertTree := (.branch false t227545 [(2,t227546)])
theorem t223991_ok : checkTreeNode 11 72 15 [2,1,0,8,11,9,5,7,6,4] [] [] t223991 = true := by
  dsimp only [t223991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227545_ok,t227546_ok]
  decide +kernel
def t223990 : CertTree := (.branch false t227543 [(7,t227544)])
theorem t223990_ok : checkTreeNode 11 72 15 [2,1,11,7,9,8,5,0,6,4] [] [] t223990 = true := by
  dsimp only [t223990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227543_ok,t227544_ok]
  decide +kernel
def t215617 : CertTree := (.branch false t223992 [(2,t223993)])
theorem t215617_ok : checkTreeNode 11 72 14 [2,1,0,6,9,10,8,5,7,4] [] [] t215617 = true := by
  dsimp only [t215617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223992_ok,t223993_ok]
  decide +kernel
def t215616 : CertTree := (.conflictDup 0 3 7 10)
theorem t215616_ok : checkTreeNode 11 72 14 [2,1,13,6,8,9,10,5,7,4] [] [] t215616 = true := by
  decide +kernel
def t215615 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t215615_ok : checkTreeNode 11 72 14 [2,1,0,6,8,9,10,5,7,4] [13] [] t215615 = true := by
  decide +kernel
def t215614 : CertTree := (.advance 5 7 t223991)
theorem t215614_ok : checkTreeNode 11 72 14 [2,1,0,8,11,9,5,7,6,4] [] [] t215614 = true := by
  dsimp only [t215614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223991_ok]
  decide +kernel
def t215613 : CertTree := (.conflictDup 3 6 6 9)
theorem t215613_ok : checkTreeNode 11 72 14 [2,1,0,9,8,7,5,13,6,4] [11] [] t215613 = true := by
  decide +kernel
def t215612 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t215612_ok : checkTreeNode 11 72 14 [2,1,13,9,8,7,5,0,6,4] [11] [] t215612 = true := by
  decide +kernel
def t215611 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215611_ok : checkTreeNode 11 72 14 [2,1,0,9,8,7,5,0,6,4] [13,11] [] t215611 = true := by
  decide +kernel
def t215610 : CertTree := (.conflictDup 3 6 6 9)
theorem t215610_ok : checkTreeNode 11 72 14 [2,1,0,8,9,7,5,13,6,4] [11] [] t215610 = true := by
  decide +kernel
def t215609 : CertTree := (.conflictDup 2 4 4 7)
theorem t215609_ok : checkTreeNode 11 72 14 [2,1,13,8,9,7,5,0,6,4] [11] [] t215609 = true := by
  decide +kernel
def t215608 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215608_ok : checkTreeNode 11 72 14 [2,1,0,8,9,7,5,0,6,4] [13,11] [] t215608 = true := by
  decide +kernel
def t215607 : CertTree := (.advance 0 3 t223990)
theorem t215607_ok : checkTreeNode 11 72 14 [2,1,11,7,9,8,5,0,6,4] [] [] t215607 = true := by
  dsimp only [t215607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223990_ok]
  decide +kernel
def t215606 : CertTree := (.conflictDup 1 3 7 9)
theorem t215606_ok : checkTreeNode 11 72 14 [2,1,13,9,7,10,5,6,8,4] [] [] t215606 = true := by
  decide +kernel
def t215605 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215605_ok : checkTreeNode 11 72 14 [2,1,0,9,7,10,5,6,8,4] [13] [] t215605 = true := by
  decide +kernel
def t198573 : CertTree := (.advance 6 8 t215617)
theorem t198573_ok : checkTreeNode 11 72 13 [2,1,0,6,9,10,8,5,7,4] [] [] t198573 = true := by
  dsimp only [t198573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215617_ok]
  decide +kernel
def t198572 : CertTree := (.branch false t215615 [(2,t215616)])
theorem t198572_ok : checkTreeNode 11 72 13 [2,1,0,6,8,9,10,5,7,4] [] [] t198572 = true := by
  dsimp only [t198572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215615_ok,t215616_ok]
  decide +kernel
def t198571 : CertTree := (.advance 7 9 t215614)
theorem t198571_ok : checkTreeNode 11 72 13 [2,1,0,8,11,9,5,7,6,4] [] [] t198571 = true := by
  dsimp only [t198571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215614_ok]
  decide +kernel
def t198570 : CertTree := (.branch false t215611 [(2,t215612),(7,t215613)])
theorem t198570_ok : checkTreeNode 11 72 13 [2,1,0,9,8,7,5,0,6,4] [11] [] t198570 = true := by
  dsimp only [t198570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215611_ok,t215612_ok,t215613_ok]
  decide +kernel
def t198569 : CertTree := (.branch false t215608 [(2,t215609),(7,t215610)])
theorem t198569_ok : checkTreeNode 11 72 13 [2,1,0,8,9,7,5,0,6,4] [11] [] t198569 = true := by
  dsimp only [t198569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215608_ok,t215609_ok,t215610_ok]
  decide +kernel
def t198568 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t198568_ok : checkTreeNode 11 72 13 [2,1,0,9,7,8,5,12,6,4] [11] [] t198568 = true := by
  decide +kernel
def t198567 : CertTree := (.conflictDup 1 3 5 7)
theorem t198567_ok : checkTreeNode 11 72 13 [2,1,12,9,7,8,5,0,6,4] [11] [] t198567 = true := by
  decide +kernel
def t198566 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198566_ok : checkTreeNode 11 72 13 [2,1,0,9,7,8,5,0,6,4] [12,11] [] t198566 = true := by
  decide +kernel
def t198565 : CertTree := (.advance 5 7 t215607)
theorem t198565_ok : checkTreeNode 11 72 13 [2,1,11,7,9,8,5,0,6,4] [] [] t198565 = true := by
  dsimp only [t198565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215607_ok]
  decide +kernel
def t198564 : CertTree := (.branch false t215605 [(2,t215606)])
theorem t198564_ok : checkTreeNode 11 72 13 [2,1,0,9,7,10,5,6,8,4] [] [] t198564 = true := by
  dsimp only [t198564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215605_ok,t215606_ok]
  decide +kernel
def t171103 : CertTree := (.advance 7 9 t198573)
theorem t171103_ok : checkTreeNode 11 72 12 [2,1,0,6,9,10,8,5,7,4] [] [] t171103 = true := by
  dsimp only [t171103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198573_ok]
  decide +kernel
def t171102 : CertTree := (.advance 7 9 t198572)
theorem t171102_ok : checkTreeNode 11 72 12 [2,1,0,6,8,9,10,5,7,4] [] [] t171102 = true := by
  dsimp only [t171102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198572_ok]
  decide +kernel
def t171101 : CertTree := (.advance 6 8 t198571)
theorem t171101_ok : checkTreeNode 11 72 12 [2,1,0,8,11,9,5,7,6,4] [] [] t171101 = true := by
  dsimp only [t171101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198571_ok]
  decide +kernel
def t171100 : CertTree := (.conflictDup 0 4 6 10)
theorem t171100_ok : checkTreeNode 11 72 12 [2,1,11,8,0,9,5,7,6,4] [] [] t171100 = true := by
  decide +kernel
def t171099 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171099_ok : checkTreeNode 11 72 12 [2,1,0,8,0,9,5,7,6,4] [11] [] t171099 = true := by
  decide +kernel
def t171098 : CertTree := (.conflictDup 3 5 5 8)
theorem t171098_ok : checkTreeNode 11 72 12 [2,1,0,11,9,7,5,8,6,4] [] [] t171098 = true := by
  decide +kernel
def t171097 : CertTree := (.conflictDup 0 3 7 9)
theorem t171097_ok : checkTreeNode 11 72 12 [2,1,11,0,9,7,5,8,6,4] [] [] t171097 = true := by
  decide +kernel
def t171096 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t171096_ok : checkTreeNode 11 72 12 [2,1,0,0,9,7,5,8,6,4] [11] [] t171096 = true := by
  decide +kernel
def t171095 : CertTree := (.conflictDup 4 6 7 10)
theorem t171095_ok : checkTreeNode 11 72 12 [2,1,0,9,11,7,5,8,6,4] [] [] t171095 = true := by
  decide +kernel
def t171094 : CertTree := (.conflictDup 0 3 7 9)
theorem t171094_ok : checkTreeNode 11 72 12 [2,1,11,9,0,7,5,8,6,4] [] [] t171094 = true := by
  decide +kernel
def t171093 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171093_ok : checkTreeNode 11 72 12 [2,1,0,9,0,7,5,8,6,4] [11] [] t171093 = true := by
  decide +kernel
def t171092 : CertTree := (.conflictDup 3 5 7 9)
theorem t171092_ok : checkTreeNode 11 72 12 [2,1,0,9,8,7,5,11,6,4] [] [] t171092 = true := by
  decide +kernel
def t171091 : CertTree := (.conflictDup 1 3 5 7)
theorem t171091_ok : checkTreeNode 11 72 12 [2,1,11,9,8,7,5,0,6,4] [] [] t171091 = true := by
  decide +kernel
def t171090 : CertTree := (.advance 5 7 t198570)
theorem t171090_ok : checkTreeNode 11 72 12 [2,1,0,9,8,7,5,0,6,4] [11] [] t171090 = true := by
  dsimp only [t171090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198570_ok]
  decide +kernel
def t171089 : CertTree := (.conflictDup 3 5 7 10)
theorem t171089_ok : checkTreeNode 11 72 12 [2,1,0,8,11,7,5,9,6,4] [] [] t171089 = true := by
  decide +kernel
def t171088 : CertTree := (.conflictDup 2 4 7 10)
theorem t171088_ok : checkTreeNode 11 72 12 [2,1,11,8,0,7,5,9,6,4] [] [] t171088 = true := by
  decide +kernel
def t171087 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171087_ok : checkTreeNode 11 72 12 [2,1,0,8,0,7,5,9,6,4] [11] [] t171087 = true := by
  decide +kernel
def t171086 : CertTree := (.conflictDup 4 7 7 10)
theorem t171086_ok : checkTreeNode 11 72 12 [2,1,0,8,9,7,5,11,6,4] [] [] t171086 = true := by
  decide +kernel
def t171085 : CertTree := (.conflictDup 1 3 5 7)
theorem t171085_ok : checkTreeNode 11 72 12 [2,1,11,8,9,7,5,0,6,4] [] [] t171085 = true := by
  decide +kernel
def t171084 : CertTree := (.advance 5 7 t198569)
theorem t171084_ok : checkTreeNode 11 72 12 [2,1,0,8,9,7,5,0,6,4] [11] [] t171084 = true := by
  dsimp only [t171084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198569_ok]
  decide +kernel
def t171083 : CertTree := (.conflictDup 4 6 7 10)
theorem t171083_ok : checkTreeNode 11 72 12 [2,1,0,9,7,11,5,8,6,4] [] [] t171083 = true := by
  decide +kernel
def t171082 : CertTree := (.conflictDup 0 3 7 9)
theorem t171082_ok : checkTreeNode 11 72 12 [2,1,11,9,7,0,5,8,6,4] [] [] t171082 = true := by
  decide +kernel
def t171081 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171081_ok : checkTreeNode 11 72 12 [2,1,0,9,7,0,5,8,6,4] [11] [] t171081 = true := by
  decide +kernel
def t171080 : CertTree := (.conflictDup 3 5 6 8)
theorem t171080_ok : checkTreeNode 11 72 12 [2,1,0,9,7,8,5,11,6,4] [] [] t171080 = true := by
  decide +kernel
def t171079 : CertTree := (.conflictDup 2 4 4 7)
theorem t171079_ok : checkTreeNode 11 72 12 [2,1,11,9,7,8,5,0,6,4] [] [] t171079 = true := by
  decide +kernel
def t171078 : CertTree := (.branch false t198566 [(2,t198567),(7,t198568)])
theorem t171078_ok : checkTreeNode 11 72 12 [2,1,0,9,7,8,5,0,6,4] [11] [] t171078 = true := by
  dsimp only [t171078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198566_ok,t198567_ok,t198568_ok]
  decide +kernel
def t171077 : CertTree := (.conflictDup 4 7 7 10)
theorem t171077_ok : checkTreeNode 11 72 12 [2,1,0,8,7,9,5,11,6,4] [] [] t171077 = true := by
  decide +kernel
def t171076 : CertTree := (.conflictDup 0 3 5 7)
theorem t171076_ok : checkTreeNode 11 72 12 [2,1,11,8,7,9,5,0,6,4] [] [] t171076 = true := by
  decide +kernel
def t171075 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t171075_ok : checkTreeNode 11 72 12 [2,1,0,8,7,9,5,0,6,4] [11] [] t171075 = true := by
  decide +kernel
def t171074 : CertTree := (.conflictDup 3 5 5 7)
theorem t171074_ok : checkTreeNode 11 72 12 [2,1,0,7,9,11,5,8,6,4] [] [] t171074 = true := by
  decide +kernel
def t171073 : CertTree := (.conflictDup 2 4 7 10)
theorem t171073_ok : checkTreeNode 11 72 12 [2,1,11,7,9,0,5,8,6,4] [] [] t171073 = true := by
  decide +kernel
def t171072 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171072_ok : checkTreeNode 11 72 12 [2,1,0,7,9,0,5,8,6,4] [11] [] t171072 = true := by
  decide +kernel
def t171071 : CertTree := (.conflictDup 4 6 7 10)
theorem t171071_ok : checkTreeNode 11 72 12 [2,1,0,7,11,8,5,9,6,4] [] [] t171071 = true := by
  decide +kernel
def t171070 : CertTree := (.conflictDup 1 4 7 10)
theorem t171070_ok : checkTreeNode 11 72 12 [2,1,11,7,0,8,5,9,6,4] [] [] t171070 = true := by
  decide +kernel
def t171069 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171069_ok : checkTreeNode 11 72 12 [2,1,0,7,0,8,5,9,6,4] [11] [] t171069 = true := by
  decide +kernel
def t171068 : CertTree := (.conflictDup 4 6 7 9)
theorem t171068_ok : checkTreeNode 11 72 12 [2,1,0,7,9,8,5,11,6,4] [] [] t171068 = true := by
  decide +kernel
def t171067 : CertTree := (.advance 1 3 t198565)
theorem t171067_ok : checkTreeNode 11 72 12 [2,1,11,7,9,8,5,0,6,4] [] [] t171067 = true := by
  dsimp only [t171067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198565_ok]
  decide +kernel
def t171066 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t171066_ok : checkTreeNode 11 72 12 [2,1,0,7,9,8,5,0,6,4] [11] [] t171066 = true := by
  decide +kernel
def t171065 : CertTree := (.conflictDup 4 6 7 9)
theorem t171065_ok : checkTreeNode 11 72 12 [2,1,0,7,8,9,5,11,6,4] [] [] t171065 = true := by
  decide +kernel
def t171064 : CertTree := (.conflictDup 0 3 5 7)
theorem t171064_ok : checkTreeNode 11 72 12 [2,1,11,7,8,9,5,0,6,4] [] [] t171064 = true := by
  decide +kernel
def t171063 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t171063_ok : checkTreeNode 11 72 12 [2,1,0,7,8,9,5,0,6,4] [11] [] t171063 = true := by
  decide +kernel
def t171062 : CertTree := (.advance 8 10 t198564)
theorem t171062_ok : checkTreeNode 11 72 12 [2,1,0,9,7,10,5,6,8,4] [] [] t171062 = true := by
  dsimp only [t171062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198564_ok]
  decide +kernel
def t135401 : CertTree := (.conflictDup 3 5 7 10)
theorem t135401_ok : checkTreeNode 11 72 11 [2,1,0,6,10,9,8,5,7,4] [] [] t135401 = true := by
  decide +kernel
def t135400 : CertTree := (.conflictDup 1 3 8 10)
theorem t135400_ok : checkTreeNode 11 72 11 [2,1,10,6,0,9,8,5,7,4] [] [] t135400 = true := by
  decide +kernel
def t135399 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135399_ok : checkTreeNode 11 72 11 [2,1,0,6,0,9,8,5,7,4] [10] [] t135399 = true := by
  decide +kernel
def t135398 : CertTree := (.advance 8 10 t171103)
theorem t135398_ok : checkTreeNode 11 72 11 [2,1,0,6,9,10,8,5,7,4] [] [] t135398 = true := by
  dsimp only [t135398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171103_ok]
  decide +kernel
def t135397 : CertTree := (.conflictDup 1 3 8 10)
theorem t135397_ok : checkTreeNode 11 72 11 [2,1,10,6,9,0,8,5,7,4] [] [] t135397 = true := by
  decide +kernel
def t135396 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135396_ok : checkTreeNode 11 72 11 [2,1,0,6,9,0,8,5,7,4] [10] [] t135396 = true := by
  decide +kernel
def t135395 : CertTree := (.conflictDup 3 5 7 10)
theorem t135395_ok : checkTreeNode 11 72 11 [2,1,0,6,10,8,9,5,7,4] [] [] t135395 = true := by
  decide +kernel
def t135394 : CertTree := (.conflictDup 1 3 8 10)
theorem t135394_ok : checkTreeNode 11 72 11 [2,1,10,6,0,8,9,5,7,4] [] [] t135394 = true := by
  decide +kernel
def t135393 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135393_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,9,5,7,4] [10] [] t135393 = true := by
  decide +kernel
def t135392 : CertTree := (.conflictDup 3 5 6 8)
theorem t135392_ok : checkTreeNode 11 72 11 [2,1,0,6,9,8,10,5,7,4] [] [] t135392 = true := by
  decide +kernel
def t135391 : CertTree := (.conflictDup 1 3 8 10)
theorem t135391_ok : checkTreeNode 11 72 11 [2,1,10,6,9,8,0,5,7,4] [] [] t135391 = true := by
  decide +kernel
def t135390 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t135390_ok : checkTreeNode 11 72 11 [2,1,0,6,9,8,0,5,7,4] [10] [] t135390 = true := by
  decide +kernel
def t135389 : CertTree := (.advance 8 10 t171102)
theorem t135389_ok : checkTreeNode 11 72 11 [2,1,0,6,8,9,10,5,7,4] [] [] t135389 = true := by
  dsimp only [t135389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171102_ok]
  decide +kernel
def t135388 : CertTree := (.conflictDup 1 3 8 10)
theorem t135388_ok : checkTreeNode 11 72 11 [2,1,10,6,8,9,0,5,7,4] [] [] t135388 = true := by
  decide +kernel
def t135387 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t135387_ok : checkTreeNode 11 72 11 [2,1,0,6,8,9,0,5,7,4] [10] [] t135387 = true := by
  decide +kernel
def t135386 : CertTree := (.conflictDup 4 6 7 10)
theorem t135386_ok : checkTreeNode 11 72 11 [2,1,0,6,10,8,7,5,9,4] [] [] t135386 = true := by
  decide +kernel
def t135385 : CertTree := (.conflictDup 0 3 8 10)
theorem t135385_ok : checkTreeNode 11 72 11 [2,1,10,6,0,8,7,5,9,4] [] [] t135385 = true := by
  decide +kernel
def t135384 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135384_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,7,5,9,4] [10] [] t135384 = true := by
  decide +kernel
def t135383 : CertTree := (.conflictDup 3 5 8 10)
theorem t135383_ok : checkTreeNode 11 72 11 [2,1,0,6,8,9,7,5,10,4] [] [] t135383 = true := by
  decide +kernel
def t135382 : CertTree := (.conflictDup 2 4 5 7)
theorem t135382_ok : checkTreeNode 11 72 11 [2,1,10,6,8,9,7,5,0,4] [] [] t135382 = true := by
  decide +kernel
def t135381 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135381_ok : checkTreeNode 11 72 11 [2,1,0,6,8,9,7,5,0,4] [10] [] t135381 = true := by
  decide +kernel
def t135380 : CertTree := (.conflictDup 4 6 7 10)
theorem t135380_ok : checkTreeNode 11 72 11 [2,1,0,6,10,7,9,5,8,4] [] [] t135380 = true := by
  decide +kernel
def t135379 : CertTree := (.conflictDup 1 4 7 10)
theorem t135379_ok : checkTreeNode 11 72 11 [2,1,10,6,0,7,9,5,8,4] [] [] t135379 = true := by
  decide +kernel
def t135378 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135378_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,9,5,8,4] [10] [] t135378 = true := by
  decide +kernel
def t135377 : CertTree := (.conflictDup 5 7 7 10)
theorem t135377_ok : checkTreeNode 11 72 11 [2,1,0,6,9,7,10,5,8,4] [] [] t135377 = true := by
  decide +kernel
def t135376 : CertTree := (.conflictDup 1 4 7 10)
theorem t135376_ok : checkTreeNode 11 72 11 [2,1,10,6,9,7,0,5,8,4] [] [] t135376 = true := by
  decide +kernel
def t135375 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t135375_ok : checkTreeNode 11 72 11 [2,1,0,6,9,7,0,5,8,4] [10] [] t135375 = true := by
  decide +kernel
def t135374 : CertTree := (.conflictDup 6 8 8 10)
theorem t135374_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,9,5,10,4] [] [] t135374 = true := by
  decide +kernel
def t135373 : CertTree := (.conflictDup 1 4 5 7)
theorem t135373_ok : checkTreeNode 11 72 11 [2,1,10,6,7,8,9,5,0,4] [] [] t135373 = true := by
  decide +kernel
def t135372 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135372_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,9,5,0,4] [10] [] t135372 = true := by
  decide +kernel
def t135371 : CertTree := (.branch false t171099 [(2,t171100),(4,t171101)])
theorem t135371_ok : checkTreeNode 11 72 11 [2,1,0,8,0,9,5,7,6,4] [] [] t135371 = true := by
  dsimp only [t135371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171099_ok,t171100_ok,t171101_ok]
  decide +kernel
def t135370 : CertTree := (.branch false t171096 [(2,t171097),(3,t171098)])
theorem t135370_ok : checkTreeNode 11 72 11 [2,1,0,0,9,7,5,8,6,4] [] [] t135370 = true := by
  dsimp only [t135370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171096_ok,t171097_ok,t171098_ok]
  decide +kernel
def t135369 : CertTree := (.branch false t171093 [(2,t171094),(4,t171095)])
theorem t135369_ok : checkTreeNode 11 72 11 [2,1,0,9,0,7,5,8,6,4] [] [] t135369 = true := by
  dsimp only [t135369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171093_ok,t171094_ok,t171095_ok]
  decide +kernel
def t135368 : CertTree := (.branch false t171090 [(2,t171091),(7,t171092)])
theorem t135368_ok : checkTreeNode 11 72 11 [2,1,0,9,8,7,5,0,6,4] [] [] t135368 = true := by
  dsimp only [t135368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171090_ok,t171091_ok,t171092_ok]
  decide +kernel
def t135367 : CertTree := (.branch false t171087 [(2,t171088),(4,t171089)])
theorem t135367_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,5,9,6,4] [] [] t135367 = true := by
  dsimp only [t135367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171087_ok,t171088_ok,t171089_ok]
  decide +kernel
def t135366 : CertTree := (.branch false t171084 [(2,t171085),(7,t171086)])
theorem t135366_ok : checkTreeNode 11 72 11 [2,1,0,8,9,7,5,0,6,4] [] [] t135366 = true := by
  dsimp only [t135366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171084_ok,t171085_ok,t171086_ok]
  decide +kernel
def t135365 : CertTree := (.branch false t171081 [(2,t171082),(5,t171083)])
theorem t135365_ok : checkTreeNode 11 72 11 [2,1,0,9,7,0,5,8,6,4] [] [] t135365 = true := by
  dsimp only [t135365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171081_ok,t171082_ok,t171083_ok]
  decide +kernel
def t135364 : CertTree := (.branch false t171078 [(2,t171079),(7,t171080)])
theorem t135364_ok : checkTreeNode 11 72 11 [2,1,0,9,7,8,5,0,6,4] [] [] t135364 = true := by
  dsimp only [t135364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171078_ok,t171079_ok,t171080_ok]
  decide +kernel
def t135363 : CertTree := (.branch false t171075 [(2,t171076),(7,t171077)])
theorem t135363_ok : checkTreeNode 11 72 11 [2,1,0,8,7,9,5,0,6,4] [] [] t135363 = true := by
  dsimp only [t135363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171075_ok,t171076_ok,t171077_ok]
  decide +kernel
def t135362 : CertTree := (.branch false t171072 [(2,t171073),(5,t171074)])
theorem t135362_ok : checkTreeNode 11 72 11 [2,1,0,7,9,0,5,8,6,4] [] [] t135362 = true := by
  dsimp only [t135362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171072_ok,t171073_ok,t171074_ok]
  decide +kernel
def t135361 : CertTree := (.branch false t171069 [(2,t171070),(4,t171071)])
theorem t135361_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,5,9,6,4] [] [] t135361 = true := by
  dsimp only [t135361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171069_ok,t171070_ok,t171071_ok]
  decide +kernel
def t135360 : CertTree := (.branch false t171066 [(2,t171067),(7,t171068)])
theorem t135360_ok : checkTreeNode 11 72 11 [2,1,0,7,9,8,5,0,6,4] [] [] t135360 = true := by
  dsimp only [t135360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171066_ok,t171067_ok,t171068_ok]
  decide +kernel
def t135359 : CertTree := (.branch false t171063 [(2,t171064),(7,t171065)])
theorem t135359_ok : checkTreeNode 11 72 11 [2,1,0,7,8,9,5,0,6,4] [] [] t135359 = true := by
  dsimp only [t135359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171063_ok,t171064_ok,t171065_ok]
  decide +kernel
def t135358 : CertTree := (.conflictDup 4 7 7 10)
theorem t135358_ok : checkTreeNode 11 72 11 [2,1,0,9,8,7,5,6,10,4] [] [] t135358 = true := by
  decide +kernel
def t135357 : CertTree := (.conflictDup 1 3 6 8)
theorem t135357_ok : checkTreeNode 11 72 11 [2,1,10,9,8,7,5,6,0,4] [] [] t135357 = true := by
  decide +kernel
def t135356 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135356_ok : checkTreeNode 11 72 11 [2,1,0,9,8,7,5,6,0,4] [10] [] t135356 = true := by
  decide +kernel
def t135355 : CertTree := (.conflictDup 3 5 5 8)
theorem t135355_ok : checkTreeNode 11 72 11 [2,1,0,8,10,7,5,6,9,4] [] [] t135355 = true := by
  decide +kernel
def t135354 : CertTree := (.conflictDup 0 3 8 10)
theorem t135354_ok : checkTreeNode 11 72 11 [2,1,10,8,0,7,5,6,9,4] [] [] t135354 = true := by
  decide +kernel
def t135353 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135353_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,5,6,9,4] [10] [] t135353 = true := by
  decide +kernel
def t135352 : CertTree := (.conflictDup 4 6 7 9)
theorem t135352_ok : checkTreeNode 11 72 11 [2,1,0,8,9,7,5,6,10,4] [] [] t135352 = true := by
  decide +kernel
def t135351 : CertTree := (.conflictDup 1 3 6 8)
theorem t135351_ok : checkTreeNode 11 72 11 [2,1,10,8,9,7,5,6,0,4] [] [] t135351 = true := by
  decide +kernel
def t135350 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135350_ok : checkTreeNode 11 72 11 [2,1,0,8,9,7,5,6,0,4] [10] [] t135350 = true := by
  decide +kernel
def t135349 : CertTree := (.advance 6 8 t171062)
theorem t135349_ok : checkTreeNode 11 72 11 [2,1,0,9,7,10,5,6,8,4] [] [] t135349 = true := by
  dsimp only [t135349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171062_ok]
  decide +kernel
def t135348 : CertTree := (.conflictDup 2 4 6 9)
theorem t135348_ok : checkTreeNode 11 72 11 [2,1,10,9,7,0,5,6,8,4] [] [] t135348 = true := by
  decide +kernel
def t135347 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135347_ok : checkTreeNode 11 72 11 [2,1,0,9,7,0,5,6,8,4] [10] [] t135347 = true := by
  decide +kernel
def t135346 : CertTree := (.conflictDup 4 7 7 10)
theorem t135346_ok : checkTreeNode 11 72 11 [2,1,0,9,7,8,5,6,10,4] [] [] t135346 = true := by
  decide +kernel
def t135345 : CertTree := (.conflictDup 1 3 6 8)
theorem t135345_ok : checkTreeNode 11 72 11 [2,1,10,9,7,8,5,6,0,4] [] [] t135345 = true := by
  decide +kernel
def t135344 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135344_ok : checkTreeNode 11 72 11 [2,1,0,9,7,8,5,6,0,4] [10] [] t135344 = true := by
  decide +kernel
def t135343 : CertTree := (.conflictDup 5 7 8 10)
theorem t135343_ok : checkTreeNode 11 72 11 [2,1,0,8,7,9,5,6,10,4] [] [] t135343 = true := by
  decide +kernel
def t135342 : CertTree := (.conflictDup 1 3 6 8)
theorem t135342_ok : checkTreeNode 11 72 11 [2,1,10,8,7,9,5,6,0,4] [] [] t135342 = true := by
  decide +kernel
def t135341 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135341_ok : checkTreeNode 11 72 11 [2,1,0,8,7,9,5,6,0,4] [10] [] t135341 = true := by
  decide +kernel
def t135340 : CertTree := (.conflictDup 4 6 6 9)
theorem t135340_ok : checkTreeNode 11 72 11 [2,1,0,7,9,10,5,6,8,4] [] [] t135340 = true := by
  decide +kernel
def t135339 : CertTree := (.conflictDup 1 4 7 10)
theorem t135339_ok : checkTreeNode 11 72 11 [2,1,10,7,9,0,5,6,8,4] [] [] t135339 = true := by
  decide +kernel
def t135338 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135338_ok : checkTreeNode 11 72 11 [2,1,0,7,9,0,5,6,8,4] [10] [] t135338 = true := by
  decide +kernel
def t135337 : CertTree := (.conflictDup 3 5 7 9)
theorem t135337_ok : checkTreeNode 11 72 11 [2,1,0,7,9,8,5,6,10,4] [] [] t135337 = true := by
  decide +kernel
def t135336 : CertTree := (.conflictDup 1 3 6 8)
theorem t135336_ok : checkTreeNode 11 72 11 [2,1,10,7,9,8,5,6,0,4] [] [] t135336 = true := by
  decide +kernel
def t135335 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135335_ok : checkTreeNode 11 72 11 [2,1,0,7,9,8,5,6,0,4] [10] [] t135335 = true := by
  decide +kernel
def t135334 : CertTree := (.conflictDup 5 7 8 10)
theorem t135334_ok : checkTreeNode 11 72 11 [2,1,0,7,8,9,5,6,10,4] [] [] t135334 = true := by
  decide +kernel
def t135333 : CertTree := (.conflictDup 1 3 6 8)
theorem t135333_ok : checkTreeNode 11 72 11 [2,1,10,7,8,9,5,6,0,4] [] [] t135333 = true := by
  decide +kernel
def t135332 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135332_ok : checkTreeNode 11 72 11 [2,1,0,7,8,9,5,6,0,4] [10] [] t135332 = true := by
  decide +kernel
def t96569 : CertTree := (.branch false t135399 [(2,t135400),(4,t135401)])
theorem t96569_ok : checkTreeNode 11 72 10 [2,1,0,6,0,9,8,5,7,4] [] [] t96569 = true := by
  dsimp only [t96569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135399_ok,t135400_ok,t135401_ok]
  decide +kernel
def t96568 : CertTree := (.branch false t135396 [(2,t135397),(5,t135398)])
theorem t96568_ok : checkTreeNode 11 72 10 [2,1,0,6,9,0,8,5,7,4] [] [] t96568 = true := by
  dsimp only [t96568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135396_ok,t135397_ok,t135398_ok]
  decide +kernel
def t96567 : CertTree := (.conflictDup 1 4 7 10)
theorem t96567_ok : checkTreeNode 11 72 10 [2,1,9,6,0,0,8,5,7,4] [] [] t96567 = true := by
  decide +kernel
def t96566 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96566_ok : checkTreeNode 11 72 10 [2,1,0,6,0,0,8,5,7,4] [9] [] t96566 = true := by
  decide +kernel
def t96565 : CertTree := (.branch false t135393 [(2,t135394),(4,t135395)])
theorem t96565_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,9,5,7,4] [] [] t96565 = true := by
  dsimp only [t96565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135393_ok,t135394_ok,t135395_ok]
  decide +kernel
def t96564 : CertTree := (.branch false t135390 [(2,t135391),(6,t135392)])
theorem t96564_ok : checkTreeNode 11 72 10 [2,1,0,6,9,8,0,5,7,4] [] [] t96564 = true := by
  dsimp only [t96564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135390_ok,t135391_ok,t135392_ok]
  decide +kernel
def t96563 : CertTree := (.conflictDup 1 4 7 10)
theorem t96563_ok : checkTreeNode 11 72 10 [2,1,9,6,0,8,0,5,7,4] [] [] t96563 = true := by
  decide +kernel
def t96562 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t96562_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,0,5,7,4] [9] [] t96562 = true := by
  decide +kernel
def t96561 : CertTree := (.conflictDup 3 5 6 8)
theorem t96561_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,9,5,7,4] [] [] t96561 = true := by
  decide +kernel
def t96560 : CertTree := (.branch false t135387 [(2,t135388),(6,t135389)])
theorem t96560_ok : checkTreeNode 11 72 10 [2,1,0,6,8,9,0,5,7,4] [] [] t96560 = true := by
  dsimp only [t96560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135387_ok,t135388_ok,t135389_ok]
  decide +kernel
def t96559 : CertTree := (.conflictDup 1 4 7 10)
theorem t96559_ok : checkTreeNode 11 72 10 [2,1,9,6,8,0,0,5,7,4] [] [] t96559 = true := by
  decide +kernel
def t96558 : CertTree := (.dual 10000 [(3333,p 0x89a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t96558_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,0,5,7,4] [9] [] t96558 = true := by
  decide +kernel
def t96557 : CertTree := (.branch false t135384 [(2,t135385),(4,t135386)])
theorem t96557_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,7,5,9,4] [] [] t96557 = true := by
  dsimp only [t96557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135384_ok,t135385_ok,t135386_ok]
  decide +kernel
def t96556 : CertTree := (.conflictDup 3 5 5 7)
theorem t96556_ok : checkTreeNode 11 72 10 [2,1,0,6,9,8,7,5,0,4] [] [] t96556 = true := by
  decide +kernel
def t96555 : CertTree := (.conflictDup 0 3 6 8)
theorem t96555_ok : checkTreeNode 11 72 10 [2,1,9,6,0,8,7,5,0,4] [] [] t96555 = true := by
  decide +kernel
def t96554 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96554_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,7,5,0,4] [9] [] t96554 = true := by
  decide +kernel
def t96553 : CertTree := (.conflictDup 3 5 7 9)
theorem t96553_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,7,5,9,4] [] [] t96553 = true := by
  decide +kernel
def t96552 : CertTree := (.branch false t135381 [(2,t135382),(8,t135383)])
theorem t96552_ok : checkTreeNode 11 72 10 [2,1,0,6,8,9,7,5,0,4] [] [] t96552 = true := by
  dsimp only [t96552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135381_ok,t135382_ok,t135383_ok]
  decide +kernel
def t96551 : CertTree := (.conflictDup 0 3 6 8)
theorem t96551_ok : checkTreeNode 11 72 10 [2,1,9,6,8,0,7,5,0,4] [] [] t96551 = true := by
  decide +kernel
def t96550 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t96550_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,7,5,0,4] [9] [] t96550 = true := by
  decide +kernel
def t96549 : CertTree := (.branch false t135378 [(2,t135379),(4,t135380)])
theorem t96549_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,9,5,8,4] [] [] t96549 = true := by
  dsimp only [t96549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135378_ok,t135379_ok,t135380_ok]
  decide +kernel
def t96548 : CertTree := (.branch false t135375 [(2,t135376),(6,t135377)])
theorem t96548_ok : checkTreeNode 11 72 10 [2,1,0,6,9,7,0,5,8,4] [] [] t96548 = true := by
  dsimp only [t96548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135375_ok,t135376_ok,t135377_ok]
  decide +kernel
def t96547 : CertTree := (.conflictDup 0 3 8 10)
theorem t96547_ok : checkTreeNode 11 72 10 [2,1,9,6,0,7,0,5,8,4] [] [] t96547 = true := by
  decide +kernel
def t96546 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t96546_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,0,5,8,4] [9] [] t96546 = true := by
  decide +kernel
def t96545 : CertTree := (.conflictDup 6 8 8 10)
theorem t96545_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,8,5,9,4] [] [] t96545 = true := by
  decide +kernel
def t96544 : CertTree := (.conflictDup 3 5 5 7)
theorem t96544_ok : checkTreeNode 11 72 10 [2,1,0,6,9,7,8,5,0,4] [] [] t96544 = true := by
  decide +kernel
def t96543 : CertTree := (.conflictDup 2 4 5 7)
theorem t96543_ok : checkTreeNode 11 72 10 [2,1,9,6,0,7,8,5,0,4] [] [] t96543 = true := by
  decide +kernel
def t96542 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96542_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,8,5,0,4] [9] [] t96542 = true := by
  decide +kernel
def t96541 : CertTree := (.conflictDup 3 5 7 9)
theorem t96541_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,0,5,9,4] [] [] t96541 = true := by
  decide +kernel
def t96540 : CertTree := (.conflictDup 3 5 6 8)
theorem t96540_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,9,5,0,4] [] [] t96540 = true := by
  decide +kernel
def t96539 : CertTree := (.conflictDup 2 4 4 6)
theorem t96539_ok : checkTreeNode 11 72 10 [2,1,9,6,8,7,0,5,0,4] [] [] t96539 = true := by
  decide +kernel
def t96538 : CertTree := (.dual 20 [(1,p 0x54a4a0a92730839441c834518828c2),(1,p 0x54a4a0a90730839439c834518828c2),(7,p 0x4a52)] [])
theorem t96538_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,0,5,0,4] [9] [] t96538 = true := by
  decide +kernel
def t96537 : CertTree := (.conflictDup 3 5 8 10)
theorem t96537_ok : checkTreeNode 11 72 10 [2,1,0,6,7,8,0,5,9,4] [] [] t96537 = true := by
  decide +kernel
def t96536 : CertTree := (.branch false t135372 [(2,t135373),(8,t135374)])
theorem t96536_ok : checkTreeNode 11 72 10 [2,1,0,6,7,8,9,5,0,4] [] [] t96536 = true := by
  dsimp only [t96536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135372_ok,t135373_ok,t135374_ok]
  decide +kernel
def t96535 : CertTree := (.conflictDup 2 4 4 6)
theorem t96535_ok : checkTreeNode 11 72 10 [2,1,9,6,7,8,0,5,0,4] [] [] t96535 = true := by
  decide +kernel
def t96534 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839439c834518828c2),(1,p 0xa4a439ce)] [])
theorem t96534_ok : checkTreeNode 11 72 10 [2,1,0,6,7,8,0,5,0,4] [9] [] t96534 = true := by
  decide +kernel
def t96533 : CertTree := (.conflictDup 4 6 7 10)
theorem t96533_ok : checkTreeNode 11 72 10 [2,1,0,0,8,9,5,7,6,4] [] [] t96533 = true := by
  decide +kernel
def t96532 : CertTree := (.conflictDup 3 5 7 10)
theorem t96532_ok : checkTreeNode 11 72 10 [2,1,0,9,8,0,5,7,6,4] [] [] t96532 = true := by
  decide +kernel
def t96531 : CertTree := (.conflictDup 1 3 8 10)
theorem t96531_ok : checkTreeNode 11 72 10 [2,1,9,0,8,0,5,7,6,4] [] [] t96531 = true := by
  decide +kernel
def t96530 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96530_ok : checkTreeNode 11 72 10 [2,1,0,0,8,0,5,7,6,4] [9] [] t96530 = true := by
  decide +kernel
def t96529 : CertTree := (.advance 8 10 t135371)
theorem t96529_ok : checkTreeNode 11 72 10 [2,1,0,8,0,9,5,7,6,4] [] [] t96529 = true := by
  dsimp only [t96529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135371_ok]
  decide +kernel
def t96528 : CertTree := (.conflictDup 3 5 7 10)
theorem t96528_ok : checkTreeNode 11 72 10 [2,1,0,8,9,0,5,7,6,4] [] [] t96528 = true := by
  decide +kernel
def t96527 : CertTree := (.conflictDup 1 3 8 10)
theorem t96527_ok : checkTreeNode 11 72 10 [2,1,9,8,0,0,5,7,6,4] [] [] t96527 = true := by
  decide +kernel
def t96526 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96526_ok : checkTreeNode 11 72 10 [2,1,0,8,0,0,5,7,6,4] [9] [] t96526 = true := by
  decide +kernel
def t96525 : CertTree := (.advance 8 10 t135370)
theorem t96525_ok : checkTreeNode 11 72 10 [2,1,0,0,9,7,5,8,6,4] [] [] t96525 = true := by
  dsimp only [t96525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135370_ok]
  decide +kernel
def t96524 : CertTree := (.advance 8 10 t135369)
theorem t96524_ok : checkTreeNode 11 72 10 [2,1,0,9,0,7,5,8,6,4] [] [] t96524 = true := by
  dsimp only [t96524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135369_ok]
  decide +kernel
def t96523 : CertTree := (.conflictDup 1 3 8 10)
theorem t96523_ok : checkTreeNode 11 72 10 [2,1,9,0,0,7,5,8,6,4] [] [] t96523 = true := by
  decide +kernel
def t96522 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t96522_ok : checkTreeNode 11 72 10 [2,1,0,0,0,7,5,8,6,4] [9] [] t96522 = true := by
  decide +kernel
def t96521 : CertTree := (.conflictDup 4 6 7 9)
theorem t96521_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,5,9,6,4] [] [] t96521 = true := by
  decide +kernel
def t96520 : CertTree := (.advance 8 10 t135368)
theorem t96520_ok : checkTreeNode 11 72 10 [2,1,0,9,8,7,5,0,6,4] [] [] t96520 = true := by
  dsimp only [t96520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135368_ok]
  decide +kernel
def t96519 : CertTree := (.conflictDup 1 3 8 10)
theorem t96519_ok : checkTreeNode 11 72 10 [2,1,9,0,8,7,5,0,6,4] [] [] t96519 = true := by
  decide +kernel
def t96518 : CertTree := (.dual 10001 [(667,p 0x15290710830d1c318818c2),(2666,p 0x890838b1c318818c2),(2667,p 0x2108)] [])
theorem t96518_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,5,0,6,4] [9] [] t96518 = true := by
  decide +kernel
def t96517 : CertTree := (.advance 8 10 t135367)
theorem t96517_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,5,9,6,4] [] [] t96517 = true := by
  dsimp only [t96517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135367_ok]
  decide +kernel
def t96516 : CertTree := (.advance 8 10 t135366)
theorem t96516_ok : checkTreeNode 11 72 10 [2,1,0,8,9,7,5,0,6,4] [] [] t96516 = true := by
  dsimp only [t96516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135366_ok]
  decide +kernel
def t96515 : CertTree := (.conflictDup 1 3 8 10)
theorem t96515_ok : checkTreeNode 11 72 10 [2,1,9,8,0,7,5,0,6,4] [] [] t96515 = true := by
  decide +kernel
def t96514 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t96514_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,5,0,6,4] [9] [] t96514 = true := by
  decide +kernel
def t96513 : CertTree := (.conflictDup 5 7 7 9)
theorem t96513_ok : checkTreeNode 11 72 10 [2,1,0,0,7,9,5,8,6,4] [] [] t96513 = true := by
  decide +kernel
def t96512 : CertTree := (.advance 8 10 t135365)
theorem t96512_ok : checkTreeNode 11 72 10 [2,1,0,9,7,0,5,8,6,4] [] [] t96512 = true := by
  dsimp only [t96512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135365_ok]
  decide +kernel
def t96511 : CertTree := (.conflictDup 1 3 8 10)
theorem t96511_ok : checkTreeNode 11 72 10 [2,1,9,0,7,0,5,8,6,4] [] [] t96511 = true := by
  decide +kernel
def t96510 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96510_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,5,8,6,4] [9] [] t96510 = true := by
  decide +kernel
def t96509 : CertTree := (.conflictDup 4 6 7 9)
theorem t96509_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,5,9,6,4] [] [] t96509 = true := by
  decide +kernel
def t96508 : CertTree := (.advance 8 10 t135364)
theorem t96508_ok : checkTreeNode 11 72 10 [2,1,0,9,7,8,5,0,6,4] [] [] t96508 = true := by
  dsimp only [t96508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135364_ok]
  decide +kernel
def t96507 : CertTree := (.conflictDup 1 3 8 10)
theorem t96507_ok : checkTreeNode 11 72 10 [2,1,9,0,7,8,5,0,6,4] [] [] t96507 = true := by
  decide +kernel
def t96506 : CertTree := (.dual 10000 [(2222,p 0xa90838b1c318818c2),(1111,p 0x10840b1c318818c2),(3334,p 0x2108)] [])
theorem t96506_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,5,0,6,4] [9] [] t96506 = true := by
  decide +kernel
def t96505 : CertTree := (.conflictDup 3 5 7 9)
theorem t96505_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,5,9,6,4] [] [] t96505 = true := by
  decide +kernel
def t96504 : CertTree := (.advance 8 10 t135363)
theorem t96504_ok : checkTreeNode 11 72 10 [2,1,0,8,7,9,5,0,6,4] [] [] t96504 = true := by
  dsimp only [t96504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135363_ok]
  decide +kernel
def t96503 : CertTree := (.conflictDup 1 3 8 10)
theorem t96503_ok : checkTreeNode 11 72 10 [2,1,9,8,7,0,5,0,6,4] [] [] t96503 = true := by
  decide +kernel
def t96502 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t96502_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,5,0,6,4] [9] [] t96502 = true := by
  decide +kernel
def t96501 : CertTree := (.conflictDup 5 7 7 9)
theorem t96501_ok : checkTreeNode 11 72 10 [2,1,0,7,0,9,5,8,6,4] [] [] t96501 = true := by
  decide +kernel
def t96500 : CertTree := (.advance 8 10 t135362)
theorem t96500_ok : checkTreeNode 11 72 10 [2,1,0,7,9,0,5,8,6,4] [] [] t96500 = true := by
  dsimp only [t96500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135362_ok]
  decide +kernel
def t96499 : CertTree := (.conflictDup 1 3 8 10)
theorem t96499_ok : checkTreeNode 11 72 10 [2,1,9,7,0,0,5,8,6,4] [] [] t96499 = true := by
  decide +kernel
def t96498 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96498_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,5,8,6,4] [9] [] t96498 = true := by
  decide +kernel
def t96497 : CertTree := (.advance 8 10 t135361)
theorem t96497_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,5,9,6,4] [] [] t96497 = true := by
  dsimp only [t96497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135361_ok]
  decide +kernel
def t96496 : CertTree := (.advance 8 10 t135360)
theorem t96496_ok : checkTreeNode 11 72 10 [2,1,0,7,9,8,5,0,6,4] [] [] t96496 = true := by
  dsimp only [t96496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135360_ok]
  decide +kernel
def t96495 : CertTree := (.conflictDup 1 3 8 10)
theorem t96495_ok : checkTreeNode 11 72 10 [2,1,9,7,0,8,5,0,6,4] [] [] t96495 = true := by
  decide +kernel
def t96494 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t96494_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,5,0,6,4] [9] [] t96494 = true := by
  decide +kernel
def t96493 : CertTree := (.conflictDup 3 5 7 9)
theorem t96493_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,5,9,6,4] [] [] t96493 = true := by
  decide +kernel
def t96492 : CertTree := (.advance 8 10 t135359)
theorem t96492_ok : checkTreeNode 11 72 10 [2,1,0,7,8,9,5,0,6,4] [] [] t96492 = true := by
  dsimp only [t96492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135359_ok]
  decide +kernel
def t96491 : CertTree := (.conflictDup 1 3 8 10)
theorem t96491_ok : checkTreeNode 11 72 10 [2,1,9,7,8,0,5,0,6,4] [] [] t96491 = true := by
  decide +kernel
def t96490 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t96490_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,5,0,6,4] [9] [] t96490 = true := by
  decide +kernel
def t96489 : CertTree := (.conflictDup 4 6 7 9)
theorem t96489_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,5,6,9,4] [] [] t96489 = true := by
  decide +kernel
def t96488 : CertTree := (.branch false t135356 [(2,t135357),(8,t135358)])
theorem t96488_ok : checkTreeNode 11 72 10 [2,1,0,9,8,7,5,6,0,4] [] [] t96488 = true := by
  dsimp only [t96488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135356_ok,t135357_ok,t135358_ok]
  decide +kernel
def t96487 : CertTree := (.conflictDup 0 3 5 7)
theorem t96487_ok : checkTreeNode 11 72 10 [2,1,9,0,8,7,5,6,0,4] [] [] t96487 = true := by
  decide +kernel
def t96486 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96486_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,5,6,0,4] [9] [] t96486 = true := by
  decide +kernel
def t96485 : CertTree := (.branch false t135353 [(2,t135354),(4,t135355)])
theorem t96485_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,5,6,9,4] [] [] t96485 = true := by
  dsimp only [t96485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135353_ok,t135354_ok,t135355_ok]
  decide +kernel
def t96484 : CertTree := (.branch false t135350 [(2,t135351),(8,t135352)])
theorem t96484_ok : checkTreeNode 11 72 10 [2,1,0,8,9,7,5,6,0,4] [] [] t96484 = true := by
  dsimp only [t96484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135350_ok,t135351_ok,t135352_ok]
  decide +kernel
def t96483 : CertTree := (.conflictDup 1 4 5 8)
theorem t96483_ok : checkTreeNode 11 72 10 [2,1,9,8,0,7,5,6,0,4] [] [] t96483 = true := by
  decide +kernel
def t96482 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96482_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,5,6,0,4] [9] [] t96482 = true := by
  decide +kernel
def t96481 : CertTree := (.conflictDup 5 7 7 9)
theorem t96481_ok : checkTreeNode 11 72 10 [2,1,0,0,7,9,5,6,8,4] [] [] t96481 = true := by
  decide +kernel
def t96480 : CertTree := (.branch false t135347 [(2,t135348),(5,t135349)])
theorem t96480_ok : checkTreeNode 11 72 10 [2,1,0,9,7,0,5,6,8,4] [] [] t96480 = true := by
  dsimp only [t96480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135347_ok,t135348_ok,t135349_ok]
  decide +kernel
def t96479 : CertTree := (.conflictDup 0 3 8 10)
theorem t96479_ok : checkTreeNode 11 72 10 [2,1,9,0,7,0,5,6,8,4] [] [] t96479 = true := by
  decide +kernel
def t96478 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96478_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,5,6,8,4] [9] [] t96478 = true := by
  decide +kernel
def t96477 : CertTree := (.conflictDup 5 7 8 10)
theorem t96477_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,5,6,9,4] [] [] t96477 = true := by
  decide +kernel
def t96476 : CertTree := (.branch false t135344 [(2,t135345),(8,t135346)])
theorem t96476_ok : checkTreeNode 11 72 10 [2,1,0,9,7,8,5,6,0,4] [] [] t96476 = true := by
  dsimp only [t96476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135344_ok,t135345_ok,t135346_ok]
  decide +kernel
def t96475 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t96475_ok : checkTreeNode 11 72 10 [2,1,9,0,7,8,5,6,0,4] [] [] t96475 = true := by
  decide +kernel
def t96474 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96474_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,5,6,0,4] [9] [] t96474 = true := by
  decide +kernel
def t96473 : CertTree := (.conflictDup 3 5 7 9)
theorem t96473_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,5,6,9,4] [] [] t96473 = true := by
  decide +kernel
def t96472 : CertTree := (.branch false t135341 [(2,t135342),(8,t135343)])
theorem t96472_ok : checkTreeNode 11 72 10 [2,1,0,8,7,9,5,6,0,4] [] [] t96472 = true := by
  dsimp only [t96472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135341_ok,t135342_ok,t135343_ok]
  decide +kernel
def t96471 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t96471_ok : checkTreeNode 11 72 10 [2,1,9,8,7,0,5,6,0,4] [] [] t96471 = true := by
  decide +kernel
def t96470 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t96470_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,5,6,0,4] [9] [] t96470 = true := by
  decide +kernel
def t96469 : CertTree := (.conflictDup 5 7 7 9)
theorem t96469_ok : checkTreeNode 11 72 10 [2,1,0,7,0,9,5,6,8,4] [] [] t96469 = true := by
  decide +kernel
def t96468 : CertTree := (.branch false t135338 [(2,t135339),(5,t135340)])
theorem t96468_ok : checkTreeNode 11 72 10 [2,1,0,7,9,0,5,6,8,4] [] [] t96468 = true := by
  dsimp only [t96468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135338_ok,t135339_ok,t135340_ok]
  decide +kernel
def t96467 : CertTree := (.conflictDup 0 3 8 10)
theorem t96467_ok : checkTreeNode 11 72 10 [2,1,9,7,0,0,5,6,8,4] [] [] t96467 = true := by
  decide +kernel
def t96466 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96466_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,5,6,8,4] [9] [] t96466 = true := by
  decide +kernel
def t96465 : CertTree := (.conflictDup 5 7 8 10)
theorem t96465_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,5,6,9,4] [] [] t96465 = true := by
  decide +kernel
def t96464 : CertTree := (.branch false t135335 [(2,t135336),(8,t135337)])
theorem t96464_ok : checkTreeNode 11 72 10 [2,1,0,7,9,8,5,6,0,4] [] [] t96464 = true := by
  dsimp only [t96464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135335_ok,t135336_ok,t135337_ok]
  decide +kernel
def t96463 : CertTree := (.conflictDup 0 4 5 8)
theorem t96463_ok : checkTreeNode 11 72 10 [2,1,9,7,0,8,5,6,0,4] [] [] t96463 = true := by
  decide +kernel
def t96462 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96462_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,5,6,0,4] [9] [] t96462 = true := by
  decide +kernel
def t96461 : CertTree := (.conflictDup 3 5 7 9)
theorem t96461_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,5,6,9,4] [] [] t96461 = true := by
  decide +kernel
def t96460 : CertTree := (.branch false t135332 [(2,t135333),(8,t135334)])
theorem t96460_ok : checkTreeNode 11 72 10 [2,1,0,7,8,9,5,6,0,4] [] [] t96460 = true := by
  dsimp only [t96460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135332_ok,t135333_ok,t135334_ok]
  decide +kernel
def t96459 : CertTree := (.dual 10002 [(357,p 0x54a4a0524e4483143988),(1072,p 0x54a4a0524e4473143188),(714,p 0xa4a4318c)] [])
theorem t96459_ok : checkTreeNode 11 72 10 [2,1,9,7,8,0,5,6,0,4] [] [] t96459 = true := by
  decide +kernel
def t96458 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t96458_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,5,6,0,4] [9] [] t96458 = true := by
  decide +kernel
def t58975 : CertTree := (.branch false t96566 [(2,t96567),(4,t96568),(5,t96569)])
theorem t58975_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,8,5,7,4] [] [] t58975 = true := by
  dsimp only [t58975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96566_ok,t96567_ok,t96568_ok,t96569_ok]
  decide +kernel
def t58974 : CertTree := (.branch false t96562 [(2,t96563),(4,t96564),(6,t96565)])
theorem t58974_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,0,5,7,4] [] [] t58974 = true := by
  dsimp only [t58974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96562_ok,t96563_ok,t96564_ok,t96565_ok]
  decide +kernel
def t58973 : CertTree := (.branch false t96558 [(2,t96559),(5,t96560),(6,t96561)])
theorem t58973_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,0,5,7,4] [] [] t58973 = true := by
  dsimp only [t58973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96558_ok,t96559_ok,t96560_ok,t96561_ok]
  decide +kernel
def t58972 : CertTree := (.conflictDup 0 3 8 10)
theorem t58972_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,0,5,7,4] [] [] t58972 = true := by
  decide +kernel
def t58971 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t58971_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,0,5,7,4] [8] [] t58971 = true := by
  decide +kernel
def t58970 : CertTree := (.conflictDup 6 8 8 10)
theorem t58970_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,7,5,8,4] [] [] t58970 = true := by
  decide +kernel
def t58969 : CertTree := (.branch false t96554 [(2,t96555),(4,t96556),(8,t96557)])
theorem t58969_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,7,5,0,4] [] [] t58969 = true := by
  dsimp only [t58969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96554_ok,t96555_ok,t96556_ok,t96557_ok]
  decide +kernel
def t58968 : CertTree := (.branch false t96550 [(2,t96551),(5,t96552),(8,t96553)])
theorem t58968_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,7,5,0,4] [] [] t58968 = true := by
  dsimp only [t58968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96550_ok,t96551_ok,t96552_ok,t96553_ok]
  decide +kernel
def t58967 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t58967_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,7,5,0,4] [] [] t58967 = true := by
  decide +kernel
def t58966 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t58966_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,7,5,0,4] [8] [] t58966 = true := by
  decide +kernel
def t58965 : CertTree := (.branch false t96546 [(2,t96547),(4,t96548),(6,t96549)])
theorem t58965_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,0,5,8,4] [] [] t58965 = true := by
  dsimp only [t58965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96546_ok,t96547_ok,t96548_ok,t96549_ok]
  decide +kernel
def t58964 : CertTree := (.branch false t96542 [(2,t96543),(4,t96544),(8,t96545)])
theorem t58964_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,8,5,0,4] [] [] t58964 = true := by
  dsimp only [t58964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96542_ok,t96543_ok,t96544_ok,t96545_ok]
  decide +kernel
def t58963 : CertTree := (.branch false t96538 [(2,t96539),(6,t96540),(8,t96541)])
theorem t58963_ok : checkTreeNode 11 72 9 [2,1,0,6,8,7,0,5,0,4] [] [] t58963 = true := by
  dsimp only [t58963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96538_ok,t96539_ok,t96540_ok,t96541_ok]
  decide +kernel
def t58962 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t58962_ok : checkTreeNode 11 72 9 [2,1,8,6,0,7,0,5,0,4] [] [] t58962 = true := by
  decide +kernel
def t58961 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t58961_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,0,5,0,4] [8] [] t58961 = true := by
  decide +kernel
def t58960 : CertTree := (.conflictDup 3 5 7 9)
theorem t58960_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,0,5,8,4] [] [] t58960 = true := by
  decide +kernel
def t58959 : CertTree := (.conflictDup 3 5 6 8)
theorem t58959_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,8,5,0,4] [] [] t58959 = true := by
  decide +kernel
def t58958 : CertTree := (.branch false t96534 [(2,t96535),(6,t96536),(8,t96537)])
theorem t58958_ok : checkTreeNode 11 72 9 [2,1,0,6,7,8,0,5,0,4] [] [] t58958 = true := by
  dsimp only [t58958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96534_ok,t96535_ok,t96536_ok,t96537_ok]
  decide +kernel
def t58957 : CertTree := (.dual 10000 [(1081,p 0xa9494154473143188),(270,p 0xa9494134463143188),(541,p 0x54a4a089a318a)] [])
theorem t58957_ok : checkTreeNode 11 72 9 [2,1,8,6,7,0,0,5,0,4] [] [] t58957 = true := by
  decide +kernel
def t58956 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t58956_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,0,5,0,4] [8] [] t58956 = true := by
  decide +kernel
def t58955 : CertTree := (.conflictDup 5 7 7 9)
theorem t58955_ok : checkTreeNode 11 72 9 [2,1,0,0,0,8,5,7,6,4] [] [] t58955 = true := by
  decide +kernel
def t58954 : CertTree := (.branch false t96530 [(2,t96531),(3,t96532),(5,t96533)])
theorem t58954_ok : checkTreeNode 11 72 9 [2,1,0,0,8,0,5,7,6,4] [] [] t58954 = true := by
  dsimp only [t58954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96530_ok,t96531_ok,t96532_ok,t96533_ok]
  decide +kernel
def t58953 : CertTree := (.branch false t96526 [(2,t96527),(4,t96528),(5,t96529)])
theorem t58953_ok : checkTreeNode 11 72 9 [2,1,0,8,0,0,5,7,6,4] [] [] t58953 = true := by
  dsimp only [t58953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96526_ok,t96527_ok,t96528_ok,t96529_ok]
  decide +kernel
def t58952 : CertTree := (.dual 1 [(1,p 0x6962108)] [])
theorem t58952_ok : checkTreeNode 11 72 9 [2,1,8,0,0,0,5,7,6,4] [] [] t58952 = true := by
  decide +kernel
def t58951 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t58951_ok : checkTreeNode 11 72 9 [2,1,0,0,0,0,5,7,6,4] [8] [] t58951 = true := by
  decide +kernel
def t58950 : CertTree := (.branch false t96522 [(2,t96523),(3,t96524),(4,t96525)])
theorem t58950_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,5,8,6,4] [] [] t58950 = true := by
  dsimp only [t58950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96522_ok,t96523_ok,t96524_ok,t96525_ok]
  decide +kernel
def t58949 : CertTree := (.branch false t96518 [(2,t96519),(3,t96520),(7,t96521)])
theorem t58949_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,5,0,6,4] [] [] t58949 = true := by
  dsimp only [t58949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96518_ok,t96519_ok,t96520_ok,t96521_ok]
  decide +kernel
def t58948 : CertTree := (.branch false t96514 [(2,t96515),(4,t96516),(7,t96517)])
theorem t58948_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,5,0,6,4] [] [] t58948 = true := by
  dsimp only [t58948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96514_ok,t96515_ok,t96516_ok,t96517_ok]
  decide +kernel
def t58947 : CertTree := (.dual 10000 [(10000,p 0x2108162108)] [])
theorem t58947_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,5,0,6,4] [] [] t58947 = true := by
  decide +kernel
def t58946 : CertTree := (.dual 10000 [(3333,p 0x42102c91c318818c2),(6667,p 0x2108162108)] [])
theorem t58946_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,5,0,6,4] [8] [] t58946 = true := by
  decide +kernel
def t58945 : CertTree := (.branch false t96510 [(2,t96511),(3,t96512),(5,t96513)])
theorem t58945_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,5,8,6,4] [] [] t58945 = true := by
  dsimp only [t58945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96510_ok,t96511_ok,t96512_ok,t96513_ok]
  decide +kernel
def t58944 : CertTree := (.branch false t96506 [(2,t96507),(3,t96508),(7,t96509)])
theorem t58944_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,5,0,6,4] [] [] t58944 = true := by
  dsimp only [t58944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96506_ok,t96507_ok,t96508_ok,t96509_ok]
  decide +kernel
def t58943 : CertTree := (.branch false t96502 [(2,t96503),(5,t96504),(7,t96505)])
theorem t58943_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,5,0,6,4] [] [] t58943 = true := by
  dsimp only [t58943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96502_ok,t96503_ok,t96504_ok,t96505_ok]
  decide +kernel
def t58942 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t58942_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,5,0,6,4] [] [] t58942 = true := by
  decide +kernel
def t58941 : CertTree := (.dual 50 [(3,p 0x54a41c990628f2c518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0x54841c78e628b1c318818c2),(1,p 0x842078c628b1c318818c2)] [])
theorem t58941_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,5,0,6,4] [8] [] t58941 = true := by
  decide +kernel
def t58940 : CertTree := (.branch false t96498 [(2,t96499),(4,t96500),(5,t96501)])
theorem t58940_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,5,8,6,4] [] [] t58940 = true := by
  dsimp only [t58940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96498_ok,t96499_ok,t96500_ok,t96501_ok]
  decide +kernel
def t58939 : CertTree := (.branch false t96494 [(2,t96495),(4,t96496),(7,t96497)])
theorem t58939_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,5,0,6,4] [] [] t58939 = true := by
  dsimp only [t58939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96494_ok,t96495_ok,t96496_ok,t96497_ok]
  decide +kernel
def t58938 : CertTree := (.branch false t96490 [(2,t96491),(5,t96492),(7,t96493)])
theorem t58938_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,5,0,6,4] [] [] t58938 = true := by
  dsimp only [t58938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96490_ok,t96491_ok,t96492_ok,t96493_ok]
  decide +kernel
def t58937 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t58937_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,5,0,6,4] [] [] t58937 = true := by
  decide +kernel
def t58936 : CertTree := (.dual 10002 [(1667,p 0x54941c79a314824418820c2),(1666,p 0x21081a294a),(1667,p 0x1a294a)] [])
theorem t58936_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,5,0,6,4] [8] [] t58936 = true := by
  decide +kernel
def t58935 : CertTree := (.conflictDup 5 7 8 10)
theorem t58935_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,5,6,8,4] [] [] t58935 = true := by
  decide +kernel
def t58934 : CertTree := (.branch false t96486 [(2,t96487),(3,t96488),(8,t96489)])
theorem t58934_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,5,6,0,4] [] [] t58934 = true := by
  dsimp only [t58934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96486_ok,t96487_ok,t96488_ok,t96489_ok]
  decide +kernel
def t58933 : CertTree := (.branch false t96482 [(2,t96483),(4,t96484),(8,t96485)])
theorem t58933_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,5,6,0,4] [] [] t58933 = true := by
  dsimp only [t58933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96482_ok,t96483_ok,t96484_ok,t96485_ok]
  decide +kernel
def t58932 : CertTree := (.conflictDup 0 3 6 8)
theorem t58932_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,5,6,0,4] [] [] t58932 = true := by
  decide +kernel
def t58931 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t58931_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,5,6,0,4] [8] [] t58931 = true := by
  decide +kernel
def t58930 : CertTree := (.branch false t96478 [(2,t96479),(3,t96480),(5,t96481)])
theorem t58930_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,5,6,8,4] [] [] t58930 = true := by
  dsimp only [t58930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96478_ok,t96479_ok,t96480_ok,t96481_ok]
  decide +kernel
def t58929 : CertTree := (.branch false t96474 [(2,t96475),(3,t96476),(8,t96477)])
theorem t58929_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,5,6,0,4] [] [] t58929 = true := by
  dsimp only [t58929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96474_ok,t96475_ok,t96476_ok,t96477_ok]
  decide +kernel
def t58928 : CertTree := (.branch false t96470 [(2,t96471),(5,t96472),(8,t96473)])
theorem t58928_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,5,6,0,4] [] [] t58928 = true := by
  dsimp only [t58928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96470_ok,t96471_ok,t96472_ok,t96473_ok]
  decide +kernel
def t58927 : CertTree := (.conflictDup 0 3 6 8)
theorem t58927_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,5,6,0,4] [] [] t58927 = true := by
  decide +kernel
def t58926 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t58926_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,5,6,0,4] [8] [] t58926 = true := by
  decide +kernel
def t58925 : CertTree := (.branch false t96466 [(2,t96467),(4,t96468),(5,t96469)])
theorem t58925_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,5,6,8,4] [] [] t58925 = true := by
  dsimp only [t58925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96466_ok,t96467_ok,t96468_ok,t96469_ok]
  decide +kernel
def t58924 : CertTree := (.branch false t96462 [(2,t96463),(4,t96464),(8,t96465)])
theorem t58924_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,5,6,0,4] [] [] t58924 = true := by
  dsimp only [t58924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96462_ok,t96463_ok,t96464_ok,t96465_ok]
  decide +kernel
def t58923 : CertTree := (.branch false t96458 [(2,t96459),(5,t96460),(8,t96461)])
theorem t58923_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,5,6,0,4] [] [] t58923 = true := by
  dsimp only [t58923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96458_ok,t96459_ok,t96460_ok,t96461_ok]
  decide +kernel
def t58922 : CertTree := (.conflictDup 0 3 6 8)
theorem t58922_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,5,6,0,4] [] [] t58922 = true := by
  decide +kernel
def t58921 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t58921_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,5,6,0,4] [8] [] t58921 = true := by
  decide +kernel
def t30041 : CertTree := (.branch false t58971 [(2,t58972),(4,t58973),(5,t58974),(6,t58975)])
theorem t30041_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,0,5,7,4] [] [] t30041 = true := by
  dsimp only [t30041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58971_ok,t58972_ok,t58973_ok,t58974_ok,t58975_ok]
  decide +kernel
def t30040 : CertTree := (.branch false t58966 [(2,t58967),(4,t58968),(5,t58969),(8,t58970)])
theorem t30040_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,7,5,0,4] [] [] t30040 = true := by
  dsimp only [t30040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58966_ok,t58967_ok,t58968_ok,t58969_ok,t58970_ok]
  decide +kernel
def t30039 : CertTree := (.branch false t58961 [(2,t58962),(4,t58963),(6,t58964),(8,t58965)])
theorem t30039_ok : checkTreeNode 11 72 8 [2,1,0,6,0,7,0,5,0,4] [] [] t30039 = true := by
  dsimp only [t30039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58961_ok,t58962_ok,t58963_ok,t58964_ok,t58965_ok]
  decide +kernel
def t30038 : CertTree := (.branch false t58956 [(2,t58957),(5,t58958),(6,t58959),(8,t58960)])
theorem t30038_ok : checkTreeNode 11 72 8 [2,1,0,6,7,0,0,5,0,4] [] [] t30038 = true := by
  dsimp only [t30038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58956_ok,t58957_ok,t58958_ok,t58959_ok,t58960_ok]
  decide +kernel
def t30037 : CertTree := (.dual 10001 [(1667,p 0x2a52504513462902946),(833,p 0x152928227962948)] [])
theorem t30037_ok : checkTreeNode 11 72 8 [2,1,7,6,0,0,0,5,0,4] [] [] t30037 = true := by
  decide +kernel
def t30036 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t30036_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,0,5,0,4] [7] [] t30036 = true := by
  decide +kernel
def t30035 : CertTree := (.branch false t58951 [(2,t58952),(3,t58953),(4,t58954),(5,t58955)])
theorem t30035_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,5,7,6,4] [] [] t30035 = true := by
  dsimp only [t30035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58951_ok,t58952_ok,t58953_ok,t58954_ok,t58955_ok]
  decide +kernel
def t30034 : CertTree := (.branch false t58946 [(2,t58947),(3,t58948),(4,t58949),(7,t58950)])
theorem t30034_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,5,0,6,4] [] [] t30034 = true := by
  dsimp only [t30034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58946_ok,t58947_ok,t58948_ok,t58949_ok,t58950_ok]
  decide +kernel
def t30033 : CertTree := (.branch false t58941 [(2,t58942),(3,t58943),(5,t58944),(7,t58945)])
theorem t30033_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,5,0,6,4] [] [] t30033 = true := by
  dsimp only [t30033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58941_ok,t58942_ok,t58943_ok,t58944_ok,t58945_ok]
  decide +kernel
def t30032 : CertTree := (.branch false t58936 [(2,t58937),(4,t58938),(5,t58939),(7,t58940)])
theorem t30032_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,5,0,6,4] [] [] t30032 = true := by
  dsimp only [t30032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58936_ok,t58937_ok,t58938_ok,t58939_ok,t58940_ok]
  decide +kernel
def t30031 : CertTree := (.conflictDup 0 3 8 10)
theorem t30031_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,5,0,6,4] [] [] t30031 = true := by
  decide +kernel
def t30030 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t30030_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,5,0,6,4] [7] [] t30030 = true := by
  decide +kernel
def t30029 : CertTree := (.conflictDup 6 8 8 10)
theorem t30029_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,5,6,7,4] [] [] t30029 = true := by
  decide +kernel
def t30028 : CertTree := (.branch false t58931 [(2,t58932),(3,t58933),(4,t58934),(8,t58935)])
theorem t30028_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,5,6,0,4] [] [] t30028 = true := by
  dsimp only [t30028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58931_ok,t58932_ok,t58933_ok,t58934_ok,t58935_ok]
  decide +kernel
def t30027 : CertTree := (.branch false t58926 [(2,t58927),(3,t58928),(5,t58929),(8,t58930)])
theorem t30027_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,5,6,0,4] [] [] t30027 = true := by
  dsimp only [t30027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58926_ok,t58927_ok,t58928_ok,t58929_ok,t58930_ok]
  decide +kernel
def t30026 : CertTree := (.branch false t58921 [(2,t58922),(4,t58923),(5,t58924),(8,t58925)])
theorem t30026_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,5,6,0,4] [] [] t30026 = true := by
  dsimp only [t30026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58921_ok,t58922_ok,t58923_ok,t58924_ok,t58925_ok]
  decide +kernel
def t30025 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t30025_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,5,6,0,4] [] [] t30025 = true := by
  decide +kernel
def t30024 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t30024_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,5,6,0,4] [7] [] t30024 = true := by
  decide +kernel
def t12370 : CertTree := (.branch false t30036 [(2,t30037),(4,t30038),(5,t30039),(6,t30040),(8,t30041)])
theorem t12370_ok : checkTreeNode 11 72 7 [2,1,0,6,0,0,0,5,0,4] [] [] t12370 = true := by
  dsimp only [t12370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30036_ok,t30037_ok,t30038_ok,t30039_ok,t30040_ok,t30041_ok]
  decide +kernel
def t12369 : CertTree := (.dual 1 [(1,p 0x25291e6962108)] [])
theorem t12369_ok : checkTreeNode 11 72 7 [2,1,6,0,0,0,0,5,0,4] [] [] t12369 = true := by
  decide +kernel
def t12368 : CertTree := (.dual 30 [(1,p 0x2a525055544f34518828c2),(2,p 0x2a52505513cd2c418820c2),(2,p 0x2a52503cf34b1c318818c2),(1,p 0x29291e6962108)] [])
theorem t12368_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,0,5,0,4] [6] [] t12368 = true := by
  decide +kernel
def t12367 : CertTree := (.branch false t30030 [(2,t30031),(3,t30032),(4,t30033),(5,t30034),(7,t30035)])
theorem t12367_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,5,0,6,4] [] [] t12367 = true := by
  dsimp only [t12367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30030_ok,t30031_ok,t30032_ok,t30033_ok,t30034_ok,t30035_ok]
  decide +kernel
def t12366 : CertTree := (.branch false t30024 [(2,t30025),(3,t30026),(4,t30027),(5,t30028),(8,t30029)])
theorem t12366_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,5,6,0,4] [] [] t12366 = true := by
  dsimp only [t12366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30024_ok,t30025_ok,t30026_ok,t30027_ok,t30028_ok,t30029_ok]
  decide +kernel
end Pure11L72
