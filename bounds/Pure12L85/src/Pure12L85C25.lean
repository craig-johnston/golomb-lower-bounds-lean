import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t20247 : CertTree := (.dual 10000 [(117,p 0x5cb41c990628f1c83162882),(430,p 0x5cb41c990628f1883162882),(117,p 0x5cb41c890628f1883162882),(78,p 0x5cb41c88e628b1483122082),(860,p 0x44841c78c628910830e1882),(195,p 0x1121070e630910830e1882)] [])
theorem t20247_ok : checkTreeNode 12 85 8 [2,0,1,0,6,0,3,0,7,5,4] [] [] t20247 = true := by
  decide +kernel
def t20246 : CertTree := (.dual 10003 [(755,p 0xb96940b49c990628f1883162882),(283,p 0xb96940a49c890628b1483122082),(188,p 0x4a521cc60e1882),(378,p 0x18c60e1882)] [])
theorem t20246_ok : checkTreeNode 12 85 8 [2,0,1,0,6,0,3,7,0,5,4] [] [] t20246 = true := by
  decide +kernel
def t20245 : CertTree := (.dual 10000 [(117,p 0xbae5a0e250610828f1c83162882),(430,p 0xbae5a0e250610828f1883162882),(117,p 0xbae5a0e210610828f1883162882),(78,p 0x5d72d0710830b1483122082),(860,p 0x2e890838910830e1882),(195,p 0x26890838910830e1882)] [])
theorem t20245_ok : checkTreeNode 12 85 8 [2,0,1,0,6,7,3,0,0,5,4] [] [] t20245 = true := by
  decide +kernel
def t20244 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t20244_ok : checkTreeNode 12 85 8 [2,0,1,7,6,0,3,0,0,5,4] [] [] t20244 = true := by
  decide +kernel
def t20243 : CertTree := (.conflictDup 0 2 9 11)
theorem t20243_ok : checkTreeNode 12 85 8 [2,7,1,0,6,0,3,0,0,5,4] [] [] t20243 = true := by
  decide +kernel
def t20242 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t20242_ok : checkTreeNode 12 85 8 [2,0,1,0,6,0,3,0,0,5,4] [7] [] t20242 = true := by
  decide +kernel
def t9231 : CertTree := (.dual 10000 [(117,p 0xb96839344f1c83162882),(430,p 0xb96839344f1883162882),(117,p 0xb96839144f1883162882),(78,p 0xb9683913cb1483122082),(860,p 0x890838f34910830e1882),(195,p 0x890838f2c910830e1882)] [])
theorem t9231_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,3,0,6,5,4] [] [] t9231 = true := by
  decide +kernel
def t9230 : CertTree := (.conflictDup 6 8 9 11)
theorem t9230_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,3,6,0,5,4] [] [] t9230 = true := by
  decide +kernel
def t9229 : CertTree := (.conflictDup 5 7 9 11)
theorem t9229_ok : checkTreeNode 12 85 7 [2,0,1,0,0,6,3,0,0,5,4] [] [] t9229 = true := by
  decide +kernel
def t9228 : CertTree := (.branch false t20242 [(1,t20243),(3,t20244),(5,t20245),(7,t20246),(8,t20247)])
theorem t9228_ok : checkTreeNode 12 85 7 [2,0,1,0,6,0,3,0,0,5,4] [] [] t9228 = true := by
  dsimp only [t9228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20242_ok,t20243_ok,t20244_ok,t20245_ok,t20246_ok,t20247_ok]
  decide +kernel
def t9227 : CertTree := (.dual 10001 [(60,p 0x175c941c89e39481ca3162882),(181,p 0x175c941c89e39481ca3122082),(964,p 0x175c941c89e314814a3122082),(60,p 0x1754941c89e314814a3122082),(181,p 0x174c841c89e314814a3122082),(120,p 0xba2420e3cd14a4122082),(121,p 0x26890838f14a50e1882)] [])
theorem t9227_ok : checkTreeNode 12 85 7 [2,0,1,6,0,0,3,0,0,5,4] [] [] t9227 = true := by
  decide +kernel
def t9226 : CertTree := (.conflictDup 0 3 9 11)
theorem t9226_ok : checkTreeNode 12 85 7 [2,6,1,0,0,0,3,0,0,5,4] [] [] t9226 = true := by
  decide +kernel
def t9225 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t9225_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,3,0,0,5,4] [6] [] t9225 = true := by
  decide +kernel
def t9224 : CertTree := (.dual 10003 [(109,p 0xbae59cc54f1c831a3082),(108,p 0xba641cc3cd1883122082),(870,p 0xba641cc3cd1483122082),(761,p 0x99e39cc3c910830e1882)] [])
theorem t9224_ok : checkTreeNode 12 85 7 [2,0,1,0,0,3,0,0,6,5,4] [] [] t9224 = true := by
  decide +kernel
def t9223 : CertTree := (.dual 10 [(1,p 0x172d282641cc44d1883122082),(1,p 0x1525282239cc34910830e1882)] [])
theorem t9223_ok : checkTreeNode 12 85 7 [2,0,1,0,0,3,0,6,0,5,4] [] [] t9223 = true := by
  decide +kernel
def t9222 : CertTree := (.conflictDup 5 7 9 11)
theorem t9222_ok : checkTreeNode 12 85 7 [2,0,1,0,0,3,6,0,0,5,4] [] [] t9222 = true := by
  decide +kernel
def t9221 : CertTree := (.conflictDup 4 6 9 11)
theorem t9221_ok : checkTreeNode 12 85 7 [2,0,1,0,6,3,0,0,0,5,4] [] [] t9221 = true := by
  decide +kernel
def t9220 : CertTree := (.dual 10001 [(60,p 0x175d320e61e39481ca3162882),(181,p 0x175d320e61e39481ca3122082),(964,p 0x175d320e61e314814a3122082),(60,p 0x1755320e61e314814a3122082),(181,p 0x174d120e61e314814a3122082),(120,p 0xba288e730d14a4122082),(121,p 0x268a239cc14a50e1882)] [])
theorem t9220_ok : checkTreeNode 12 85 7 [2,0,1,6,0,3,0,0,0,5,4] [] [] t9220 = true := by
  decide +kernel
def t9219 : CertTree := (.conflictDup 0 3 9 11)
theorem t9219_ok : checkTreeNode 12 85 7 [2,6,1,0,0,3,0,0,0,5,4] [] [] t9219 = true := by
  decide +kernel
def t9218 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t9218_ok : checkTreeNode 12 85 7 [2,0,1,0,0,3,0,0,0,5,4] [6] [] t9218 = true := by
  decide +kernel
def t9217 : CertTree := (.dual 10001 [(1667,p 0xba278e628b14830e1882),(833,p 0x99e78c628b14830e1882),(833,p 0x1e318c),(834,p 0x39ce)] [])
theorem t9217_ok : checkTreeNode 12 85 7 [2,0,1,0,3,0,0,0,6,5,4] [] [] t9217 = true := by
  decide +kernel
def t9216 : CertTree := (.dual 10000 [(139,p 0x172d282e990628d1883162882),(694,p 0x172d282a990628d1883162882),(139,p 0x172d282a890628b1483162882),(139,p 0x172d2822890628b14830e1882),(417,p 0x4a523cd18c50e1882)] [])
theorem t9216_ok : checkTreeNode 12 85 7 [2,0,1,0,3,0,0,6,0,5,4] [] [] t9216 = true := by
  decide +kernel
def t9215 : CertTree := (.dual 10000 [(714,p 0x175cb41c890628d1883162882),(715,p 0x174c841c78e628b14830e1882),(357,p 0x2a890838f1cc50e1882)] [])
theorem t9215_ok : checkTreeNode 12 85 7 [2,0,1,0,3,0,6,0,0,5,4] [] [] t9215 = true := by
  decide +kernel
def t9214 : CertTree := (.conflictDup 4 6 9 11)
theorem t9214_ok : checkTreeNode 12 85 7 [2,0,1,0,3,6,0,0,0,5,4] [] [] t9214 = true := by
  decide +kernel
def t9213 : CertTree := (.conflictDup 3 5 9 11)
theorem t9213_ok : checkTreeNode 12 85 7 [2,0,1,6,3,0,0,0,0,5,4] [] [] t9213 = true := by
  decide +kernel
def t9212 : CertTree := (.conflictDup 0 3 9 11)
theorem t9212_ok : checkTreeNode 12 85 7 [2,6,1,0,3,0,0,0,0,5,4] [] [] t9212 = true := by
  decide +kernel
def t9211 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t9211_ok : checkTreeNode 12 85 7 [2,0,1,0,3,0,0,0,0,5,4] [6] [] t9211 = true := by
  decide +kernel
def t3645 : CertTree := (.branch false t9225 [(1,t9226),(3,t9227),(4,t9228),(5,t9229),(7,t9230),(8,t9231)])
theorem t3645_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,3,0,0,5,4] [] [] t3645 = true := by
  dsimp only [t3645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9225_ok,t9226_ok,t9227_ok,t9228_ok,t9229_ok,t9230_ok,t9231_ok]
  decide +kernel
def t3644 : CertTree := (.dual 10000 [(377,p 0x5cb524b96839544f1c83162882),(472,p 0x5cb524a92838f3cb1483122082),(94,p 0x5cb524a92838f3cb14830e1882),(378,p 0x5cb524992838f3cb10830e1882),(566,p 0x172d4912840f34910830e1882)] [])
theorem t3644_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,3,0,5,0,4] [] [] t3644 = true := by
  decide +kernel
def t3643 : CertTree := (.dual 10003 [(462,p 0x5d72d2816939344f1883162882),(615,p 0x5d72d2814939144b1483122082),(231,p 0x2e992941134910830e1882),(38,p 0x16a50d2c910830e1882),(39,p 0x5a9434b10840e1882),(653,p 0x5a9434b10840a1082),(39,p 0x16a50d14a50a1082)] [])
theorem t3643_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,3,5,0,0,4] [] [] t3643 = true := by
  decide +kernel
def t3642 : CertTree := (.dual 10000 [(238,p 0x5d75cb41c5a0c44f1c831a3082),(357,p 0x5d754941c4a0c3cd1883122082),(357,p 0x5d74c841c420c3cb1483122082),(715,p 0x5d74c841c420c3c910830e1882),(119,p 0xbae421034910830e1882)] [])
theorem t3642_ok : checkTreeNode 12 85 6 [2,0,1,0,0,5,3,0,0,0,4] [] [] t3642 = true := by
  decide +kernel
def t3641 : CertTree := (.dual 10002 [(435,p 0x5d75cb41c990628f1c83162882),(217,p 0x5d754941c88e628b1483122082),(652,p 0x5d74c941c78e628b14830e1882),(435,p 0x5d544841c78c628910830e1882),(218,p 0x2e9a2420e18c60e1882)] [])
theorem t3641_ok : checkTreeNode 12 85 6 [2,0,1,0,5,0,3,0,0,0,4] [] [] t3641 = true := by
  decide +kernel
def t3640 : CertTree := (.dual 10003 [(435,p 0x5d75cb41c99e39481ca3162882),(435,p 0x5d75c941c89e314814a3122082),(652,p 0x5d74c841c89a294814a3122082),(435,p 0xb528318c)] [])
theorem t3640_ok : checkTreeNode 12 85 6 [2,0,1,5,0,0,3,0,0,0,4] [] [] t3640 = true := by
  decide +kernel
def t3639 : CertTree := (.dual 10002 [(1667,p 0x5d74c941c89e58a41842082102),(1666,p 0x5d321081a294a)] [])
theorem t3639_ok : checkTreeNode 12 85 6 [2,5,1,0,0,0,3,0,0,0,4] [] [] t3639 = true := by
  decide +kernel
def t3638 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f1883162882),(1,p 0xbaeb9283913cd1483122082),(2,p 0xbaeb9083913cd1083122082),(3,p 0x2eba2420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t3638_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,3,0,0,0,4] [5] [] t3638 = true := by
  decide +kernel
def t3637 : CertTree := (.branch false t9218 [(1,t9219),(3,t9220),(4,t9221),(6,t9222),(7,t9223),(8,t9224)])
theorem t3637_ok : checkTreeNode 12 85 6 [2,0,1,0,0,3,0,0,0,5,4] [] [] t3637 = true := by
  dsimp only [t3637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9218_ok,t9219_ok,t9220_ok,t9221_ok,t9222_ok,t9223_ok,t9224_ok]
  decide +kernel
def t3636 : CertTree := (.dual 10 [(1,p 0x5cb524ba649cc3cd1883122082),(1,p 0x5cb52499e39cc3c910830e1882)] [])
theorem t3636_ok : checkTreeNode 12 85 6 [2,0,1,0,0,3,0,0,5,0,4] [] [] t3636 = true := by
  decide +kernel
def t3635 : CertTree := (.dual 10002 [(172,p 0x5d72d282649cc44d1883122082),(690,p 0x5d72d282641cc44d1883122082),(345,p 0x5d72d282241cc3cb1483122082),(517,p 0x5d525282241cc34910830e1882),(173,p 0x2e4a5218a50e1882)] [])
theorem t3635_ok : checkTreeNode 12 85 6 [2,0,1,0,0,3,0,5,0,0,4] [] [] t3635 = true := by
  decide +kernel
def t3634 : CertTree := (.dual 10000 [(238,p 0x5d75cb41c5a0c44f1c831a3082),(357,p 0x5d754941c4a0c3cd1883122082),(357,p 0x5d74c841c420c3cb1483122082),(715,p 0x5d74c841c420c3c910830e1882),(119,p 0xbae421034910830e1882)] [])
theorem t3634_ok : checkTreeNode 12 85 6 [2,0,1,0,0,3,5,0,0,0,4] [] [] t3634 = true := by
  decide +kernel
def t3633 : CertTree := (.dual 10004 [(556,p 0x5d75d728e612728f1c831a3082),(222,p 0x5d75d320e610728d1883162882),(555,p 0x175d11ce70e1882),(111,p 0x174d11ce70e1882)] [])
theorem t3633_ok : checkTreeNode 12 85 6 [2,0,1,0,5,3,0,0,0,0,4] [] [] t3633 = true := by
  decide +kernel
def t3632 : CertTree := (.dual 10002 [(417,p 0x5d75d320e61e314818a3122082),(416,p 0x5d75d320e61e314814a3122082),(417,p 0x5d755320e61e314814a3122082),(417,p 0x5d74d120e61a314814a3122082),(625,p 0xb52839ce)] [])
theorem t3632_ok : checkTreeNode 12 85 6 [2,0,1,5,0,3,0,0,0,0,4] [] [] t3632 = true := by
  decide +kernel
def t3631 : CertTree := (.dual 10002 [(1053,p 0x5d75d320e61e68a41842082102),(131,p 0x175534473986922106),(132,p 0x174d34473986922106),(263,p 0x174d33c73986922106),(789,p 0x174d13c73986922106),(395,p 0x174d13c7398314a),(132,p 0x154c8420314a)] [])
theorem t3631_ok : checkTreeNode 12 85 6 [2,5,1,0,0,3,0,0,0,0,4] [] [] t3631 = true := by
  decide +kernel
def t3630 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f1883162882),(1,p 0xbaeba641cc3cd1483122082),(2,p 0xbaeba241cc3cd1083122082),(3,p 0x2eba288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t3630_ok : checkTreeNode 12 85 6 [2,0,1,0,0,3,0,0,0,0,4] [5] [] t3630 = true := by
  decide +kernel
def t3629 : CertTree := (.branch false t9211 [(1,t9212),(3,t9213),(5,t9214),(6,t9215),(7,t9216),(8,t9217)])
theorem t3629_ok : checkTreeNode 12 85 6 [2,0,1,0,3,0,0,0,0,5,4] [] [] t3629 = true := by
  dsimp only [t3629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9211_ok,t9212_ok,t9213_ok,t9214_ok,t9215_ok,t9216_ok,t9217_ok]
  decide +kernel
def t3628 : CertTree := (.dual 9999 [(526,p 0x5cb524baa990628d1883162882),(1053,p 0x5cb524aa278e628b14830e1882),(263,p 0x5cb52499e78e628910830e1882)] [])
theorem t3628_ok : checkTreeNode 12 85 6 [2,0,1,0,3,0,0,0,5,0,4] [] [] t3628 = true := by
  decide +kernel
def t3627 : CertTree := (.dual 10000 [(1000,p 0x5d72d282a990628d1883162882),(333,p 0xbaa4a5044f18c50e1882)] [])
theorem t3627_ok : checkTreeNode 12 85 6 [2,0,1,0,3,0,0,5,0,0,4] [] [] t3627 = true := by
  decide +kernel
def t3626 : CertTree := (.dual 10002 [(682,p 0x5d75cb41c990628f1883162882),(625,p 0x5d74c841c78e628b14830e1882),(57,p 0xbae990838f1cc50e1882),(454,p 0xba6421018c60e1882)] [])
theorem t3626_ok : checkTreeNode 12 85 6 [2,0,1,0,3,0,5,0,0,0,4] [] [] t3626 = true := by
  decide +kernel
def t3625 : CertTree := (.dual 10004 [(556,p 0x5d75d728e612728f1c831a3082),(222,p 0x5d75d320e610728d1883162882),(555,p 0x175d11ce70e1882),(111,p 0x174d11ce70e1882)] [])
theorem t3625_ok : checkTreeNode 12 85 6 [2,0,1,0,3,5,0,0,0,0,4] [] [] t3625 = true := by
  decide +kernel
def t3624 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t3624_ok : checkTreeNode 12 85 6 [2,0,1,5,3,0,0,0,0,0,4] [] [] t3624 = true := by
  decide +kernel
def t3623 : CertTree := (.dual 10001 [(556,p 0x5d75d344831468c41852082902),(555,p 0x5d74d33c731458a41852082902),(1111,p 0xba689e318c),(2222,p 0xaa689e318c)] [])
theorem t3623_ok : checkTreeNode 12 85 6 [2,5,1,0,3,0,0,0,0,0,4] [] [] t3623 = true := by
  decide +kernel
def t3622 : CertTree := (.dual 48 [(2,p 0xbaebae990628f1883162882),(1,p 0xbaeba688e628d1483122082),(2,p 0xbaeba288e628d1083122082),(3,p 0x2eba289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t3622_ok : checkTreeNode 12 85 6 [2,0,1,0,3,0,0,0,0,0,4] [5] [] t3622 = true := by
  decide +kernel
def t1132 : CertTree := (.branch false t3638 [(1,t3639),(3,t3640),(4,t3641),(5,t3642),(7,t3643),(8,t3644),(9,t3645)])
theorem t1132_ok : checkTreeNode 12 85 5 [2,0,1,0,0,0,3,0,0,0,4] [] [] t1132 = true := by
  dsimp only [t1132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3638_ok,t3639_ok,t3640_ok,t3641_ok,t3642_ok,t3643_ok,t3644_ok,t3645_ok]
  decide +kernel
def t1131 : CertTree := (.dual 10000 [(117,p 0x172d6a2eb96839344f1c83162882),(430,p 0x172d6a2eb96839344f1883162882),(117,p 0x172d6a2eb96839144f1883162882),(78,p 0x172d6a2eb9683913cb1483122082),(860,p 0x172d6a2e890838f34910830e1882),(195,p 0x172d6a26890838f2c910830e1882),(3203,p 0x5ad6)] [])
theorem t1131_ok : checkTreeNode 12 85 5 [2,0,1,0,0,0,3,0,0,4,0] [] [] t1131 = true := by
  decide +kernel
def t1130 : CertTree := (.dual 10003 [(481,p 0x175cb524b96839344f1c83162882),(192,p 0x175cb524a94838f3cb1483122082),(289,p 0x175cb524990838f3cb14830e1882),(865,p 0x175cb524990838f34910830e1882),(96,p 0x5d72d4910840f2c910830e1882)] [])
theorem t1130_ok : checkTreeNode 12 85 5 [2,0,1,0,0,0,3,0,4,0,0] [] [] t1130 = true := by
  decide +kernel
def t1129 : CertTree := (.dual 10003 [(435,p 0x175d72d2816939344d1883162882),(435,p 0x175d72d2812939144d1883162082),(869,p 0xbaea92940f34910830e1882),(1304,p 0x2e5294)] [])
theorem t1129_ok : checkTreeNode 12 85 5 [2,0,1,0,0,0,3,4,0,0,0] [] [] t1129 = true := by
  decide +kernel
def t1128 : CertTree := (.dual 20 [(1,p 0x175d754941c4a0c3cf1883122082),(1,p 0x175d74c941c420c3cd1483122082),(2,p 0x175d74c841c420c3c910830e1882),(3,p 0x2e5294)] [])
theorem t1128_ok : checkTreeNode 12 85 5 [2,0,1,0,0,4,3,0,0,0,0] [] [] t1128 = true := by
  decide +kernel
def t1127 : CertTree := (.dual 10003 [(667,p 0x175d75cb41c990628f1883162882),(500,p 0x175d74c941c78e628b14830e1882),(166,p 0x175d744841c78e628b14830e1882),(167,p 0x2ebaa890838f1cc50e1882),(667,p 0x17294a0a1082),(833,p 0x2e5294)] [])
theorem t1127_ok : checkTreeNode 12 85 5 [2,0,1,0,4,0,3,0,0,0,0] [] [] t1127 = true := by
  decide +kernel
def t1126 : CertTree := (.dual 48 [(2,p 0x175d75cb41c9a2394818a3162882),(1,p 0x175d75c941c89e314814a3122082),(2,p 0xbaebae420e44f18a4122082),(3,p 0xbaeba2420e3cd14a40e1882),(1,p 0x172d4a10840d14a50a1082),(15,p 0x5ad6)] [])
theorem t1126_ok : checkTreeNode 12 85 5 [2,0,1,4,0,0,3,0,0,0,0] [] [] t1126 = true := by
  decide +kernel
def t1125 : CertTree := (.dual 48 [(2,p 0x175d75cb41c9a278c41852082902),(1,p 0x175d75c941c89e68a41842082102),(2,p 0x175d75c841c89e68841842082102),(3,p 0x175d744841c79a2908),(1,p 0xb96a5084206962108),(15,p 0x5ad6)] [])
theorem t1125_ok : checkTreeNode 12 85 5 [2,4,1,0,0,0,3,0,0,0,0] [] [] t1125 = true := by
  decide +kernel
def t1124 : CertTree := (.dual 48 [(2,p 0x2ebaeb96839344f1883162882),(1,p 0x2ebaeb9283913cd1483122082),(2,p 0x2ebaeb9083913cd1083122082),(3,p 0xbaeba2420e3cd14840e1882),(1,p 0x5cb528421034b10840a1082),(15,p 0x5ad6)] [])
theorem t1124_ok : checkTreeNode 12 85 5 [2,0,1,0,0,0,3,0,0,0,0] [4] [] t1124 = true := by
  decide +kernel
def t1123 : CertTree := (.branch false t3630 [(1,t3631),(3,t3632),(4,t3633),(6,t3634),(7,t3635),(8,t3636),(9,t3637)])
theorem t1123_ok : checkTreeNode 12 85 5 [2,0,1,0,0,3,0,0,0,0,4] [] [] t1123 = true := by
  dsimp only [t1123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3630_ok,t3631_ok,t3632_ok,t3633_ok,t3634_ok,t3635_ok,t3636_ok,t3637_ok]
  decide +kernel
def t1122 : CertTree := (.dual 10 [(1,p 0x172d6a2eba241cc3cd1883122082),(1,p 0x172d6a2e9a241cc3c910830e1882)] [])
theorem t1122_ok : checkTreeNode 12 85 5 [2,0,1,0,0,3,0,0,0,4,0] [] [] t1122 = true := by
  decide +kernel
def t1121 : CertTree := (.dual 10003 [(385,p 0x175cb524bae59cc4cf1c831a3082),(384,p 0x175cb524ba641cc3cd1483122082),(962,p 0x175cb52499e39cc34910830e1882)] [])
theorem t1121_ok : checkTreeNode 12 85 5 [2,0,1,0,0,3,0,0,4,0,0] [] [] t1121 = true := by
  decide +kernel
def t1120 : CertTree := (.dual 10001 [(769,p 0x175d72d282641cc44d1883122082),(385,p 0x175d72d282641cc3cd1483122082),(577,p 0x175d525282241cc34910830e1882),(192,p 0xbae4a5218a50e1882),(962,p 0x2e5294)] [])
theorem t1120_ok : checkTreeNode 12 85 5 [2,0,1,0,0,3,0,4,0,0,0] [] [] t1120 = true := by
  decide +kernel
def t1119 : CertTree := (.dual 20 [(1,p 0x175d754941c4a0c3cf1883122082),(1,p 0x175d74c941c420c3cd1483122082),(2,p 0x175d74c841c420c3c910830e1882),(3,p 0x2e5294)] [])
theorem t1119_ok : checkTreeNode 12 85 5 [2,0,1,0,0,3,4,0,0,0,0] [] [] t1119 = true := by
  decide +kernel
def t1118 : CertTree := (.dual 10000 [(550,p 0x175d75d728e612728f1c831a3082),(207,p 0x175d75d320e610728d1883162882),(137,p 0x2ebae99e39cc10840e1882),(92,p 0xbaeaa639ce10840e1882),(253,p 0x5d75531ce70e1882),(137,p 0x5d75511ce70e1882),(92,p 0x5d74d11ce70e1882)] [])
theorem t1118_ok : checkTreeNode 12 85 5 [2,0,1,0,4,3,0,0,0,0,0] [] [] t1118 = true := by
  decide +kernel
def t1117 : CertTree := (.dual 48 [(2,p 0x175d75d724e622394818a3162882),(1,p 0x175d75d320e61e314814a3122082),(2,p 0xbaebae890730f18a4122082),(3,p 0xbaeba288e730d14a40e1882),(1,p 0x172d4a2239ce14a50a1082),(15,p 0x5ad6)] [])
theorem t1117_ok : checkTreeNode 12 85 5 [2,0,1,4,0,3,0,0,0,0,0] [] [] t1117 = true := by
  decide +kernel
def t1116 : CertTree := (.dual 48 [(2,p 0x175d75d724e62278c41852082902),(1,p 0x175d75d320e61e68a41842082102),(2,p 0x175d75d120e61e68841842082102),(3,p 0x175d74511ce61a2908),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t1116_ok : checkTreeNode 12 85 5 [2,4,1,0,0,3,0,0,0,0,0] [] [] t1116 = true := by
  decide +kernel
def t1115 : CertTree := (.dual 48 [(2,p 0x2ebaebae49cc44f1883162882),(1,p 0x2ebaeba641cc3cd1483122082),(2,p 0x2ebaeba241cc3cd1083122082),(3,p 0xbaeba288e730d14840e1882),(1,p 0x5cb52888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t1115_ok : checkTreeNode 12 85 5 [2,0,1,0,0,3,0,0,0,0,0] [4] [] t1115 = true := by
  decide +kernel
def t1114 : CertTree := (.branch false t3622 [(1,t3623),(3,t3624),(5,t3625),(6,t3626),(7,t3627),(8,t3628),(9,t3629)])
theorem t1114_ok : checkTreeNode 12 85 5 [2,0,1,0,3,0,0,0,0,0,4] [] [] t1114 = true := by
  dsimp only [t1114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3622_ok,t3623_ok,t3624_ok,t3625_ok,t3626_ok,t3627_ok,t3628_ok,t3629_ok]
  decide +kernel
def t1113 : CertTree := (.dual 10001 [(556,p 0x172d6a2ebae990628f1883162882),(277,p 0x172d6a2eba6890628d1883162882),(278,p 0x172d6a2eaa278e628b14830e1882),(556,p 0x2e5ad45513cd18c50e1882)] [])
theorem t1113_ok : checkTreeNode 12 85 5 [2,0,1,0,3,0,0,0,0,4,0] [] [] t1113 = true := by
  decide +kernel
def t1112 : CertTree := (.dual 400 [(18,p 0x175cb524baa990628d1883162882),(2,p 0x175cb524ba688e628d1883162882),(1,p 0x175cb524aa678e628b1483162882),(2,p 0x175cb524aa678e628b1483122082),(27,p 0x175cb524aa678e628b14830e1882),(24,p 0x175cb52499e78e628b10830e1882),(4,p 0x2eb96a4933cd18c50e1882)] [])
theorem t1112_ok : checkTreeNode 12 85 5 [2,0,1,0,3,0,0,0,4,0,0] [] [] t1112 = true := by
  decide +kernel
def t1111 : CertTree := (.dual 20 [(2,p 0x175d72d282e990628d1883162882),(1,p 0xb96a50d18c50e1882),(2,p 0x2e5294)] [])
theorem t1111_ok : checkTreeNode 12 85 5 [2,0,1,0,3,0,0,4,0,0,0] [] [] t1111 = true := by
  decide +kernel
def t1110 : CertTree := (.dual 10003 [(667,p 0x175d75cb41c990628f1883162882),(500,p 0x175d74c941c78e628b14830e1882),(166,p 0x175d744841c78e628b14830e1882),(167,p 0x2ebaa890838f1cc50e1882),(667,p 0x17294a0a1082),(833,p 0x2e5294)] [])
theorem t1110_ok : checkTreeNode 12 85 5 [2,0,1,0,3,0,4,0,0,0,0] [] [] t1110 = true := by
  decide +kernel
def t1109 : CertTree := (.dual 10000 [(550,p 0x175d75d728e612728f1c831a3082),(207,p 0x175d75d320e610728d1883162882),(137,p 0x2ebae99e39cc10840e1882),(92,p 0xbaeaa639ce10840e1882),(253,p 0x5d75531ce70e1882),(137,p 0x5d75511ce70e1882),(92,p 0x5d74d11ce70e1882)] [])
theorem t1109_ok : checkTreeNode 12 85 5 [2,0,1,0,3,4,0,0,0,0,0] [] [] t1109 = true := by
  decide +kernel
def t1108 : CertTree := (.dual 48 [(2,p 0x175d75d74c8314398818c3162882),(1,p 0xbaebae9a2398a18c4122082),(2,p 0xbaebae8a2398a18c4122082),(3,p 0x5d75d144f18c50e1882),(1,p 0x2e5a9444f18c60a1082),(15,p 0x5ad6)] [])
theorem t1108_ok : checkTreeNode 12 85 5 [2,0,1,4,3,0,0,0,0,0,0] [] [] t1108 = true := by
  decide +kernel
def t1107 : CertTree := (.dual 48 [(2,p 0x175d75d74c831478c41852082902),(1,p 0x175d75d344731468a41842082102),(2,p 0x175d75d144731468841842082102),(3,p 0x175d74513c63142908),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t1107_ok : checkTreeNode 12 85 5 [2,4,1,0,3,0,0,0,0,0,0] [] [] t1107 = true := by
  decide +kernel
def t1106 : CertTree := (.dual 48 [(2,p 0x2ebaebae990628f1883162882),(1,p 0x2ebaeba688e628d1483122082),(2,p 0x2ebaeba288e628d1083122082),(3,p 0xbaeba289e318a14840e1882),(1,p 0x5cb52889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t1106_ok : checkTreeNode 12 85 5 [2,0,1,0,3,0,0,0,0,0,0] [4] [] t1106 = true := by
  decide +kernel
def t248 : CertTree := (.dual 10000 [(135,p 0x2eb96a4975d344f1883162882),(270,p 0x2eb96a4975d344d1883162882),(406,p 0x2eb96a4974d13cd1483122082),(270,p 0x2eb96a4954cf3cb1483122082),(676,p 0x2eb96a4933cf3c910830e1882)] [])
theorem t248_ok : checkTreeNode 12 85 4 [2,0,1,0,0,0,0,0,3,0,0] [] [] t248 = true := by
  decide +kernel
def t247 : CertTree := (.dual 10003 [(435,p 0x2ebae5a505d344d1883162882),(435,p 0x2ebae5a504d144d1883162082),(869,p 0x2ebaa4a5044f34910830e1882),(1304,p 0x2e5294)] [])
theorem t247_ok : checkTreeNode 12 85 4 [2,0,1,0,0,0,0,3,0,0,0] [] [] t247 = true := by
  decide +kernel
def t246 : CertTree := (.branch false t1124 [(1,t1125),(3,t1126),(4,t1127),(5,t1128),(7,t1129),(8,t1130),(9,t1131),(10,t1132)])
theorem t246_ok : checkTreeNode 12 85 4 [2,0,1,0,0,0,3,0,0,0,0] [] [] t246 = true := by
  dsimp only [t246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1124_ok,t1125_ok,t1126_ok,t1127_ok,t1128_ok,t1129_ok,t1130_ok,t1131_ok,t1132_ok]
  decide +kernel
def t245 : CertTree := (.branch false t1115 [(1,t1116),(3,t1117),(4,t1118),(6,t1119),(7,t1120),(8,t1121),(9,t1122),(10,t1123)])
theorem t245_ok : checkTreeNode 12 85 4 [2,0,1,0,0,3,0,0,0,0,0] [] [] t245 = true := by
  dsimp only [t245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1115_ok,t1116_ok,t1117_ok,t1118_ok,t1119_ok,t1120_ok,t1121_ok,t1122_ok,t1123_ok]
  decide +kernel
def t244 : CertTree := (.branch false t1106 [(1,t1107),(3,t1108),(5,t1109),(6,t1110),(7,t1111),(8,t1112),(9,t1113),(10,t1114)])
theorem t244_ok : checkTreeNode 12 85 4 [2,0,1,0,3,0,0,0,0,0,0] [] [] t244 = true := by
  dsimp only [t244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1106_ok,t1107_ok,t1108_ok,t1109_ok,t1110_ok,t1111_ok,t1112_ok,t1113_ok,t1114_ok]
  decide +kernel
end Pure12L85
