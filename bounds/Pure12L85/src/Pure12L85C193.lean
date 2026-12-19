import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202470 : CertTree := (.conflictDup 0 4 7 11)
theorem t202470_ok : checkTreeNode 12 85 15 [1,9,13,6,0,2,5,14,4,8,3] [] [] t202470 = true := by
  decide +kernel
def t202469 : CertTree := (.conflictDup 1 3 3 6)
theorem t202469_ok : checkTreeNode 12 85 15 [1,9,13,6,14,2,5,0,4,8,3] [] [] t202469 = true := by
  decide +kernel
def t202468 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202468_ok : checkTreeNode 12 85 15 [1,9,13,6,0,2,5,0,4,8,3] [14] [] t202468 = true := by
  decide +kernel
def t188829 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188829_ok : checkTreeNode 12 85 14 [1,9,0,6,0,2,5,13,4,8,3] [] [] t188829 = true := by
  decide +kernel
def t188828 : CertTree := (.conflictDup 4 6 8 11)
theorem t188828_ok : checkTreeNode 12 85 14 [1,9,0,6,13,2,5,0,4,8,3] [] [] t188828 = true := by
  decide +kernel
def t188827 : CertTree := (.branch false t202468 [(4,t202469),(7,t202470)])
theorem t188827_ok : checkTreeNode 12 85 14 [1,9,13,6,0,2,5,0,4,8,3] [] [] t188827 = true := by
  dsimp only [t188827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202468_ok,t202469_ok,t202470_ok]
  decide +kernel
def t188826 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t188826_ok : checkTreeNode 12 85 14 [1,9,0,6,0,2,5,0,4,8,3] [13] [] t188826 = true := by
  decide +kernel
def t162094 : CertTree := (.branch false t188826 [(2,t188827),(4,t188828),(7,t188829)])
theorem t162094_ok : checkTreeNode 12 85 13 [1,9,0,6,0,2,5,0,4,8,3] [] [] t162094 = true := by
  dsimp only [t162094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188826_ok,t188827_ok,t188828_ok,t188829_ok]
  decide +kernel
def t162093 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t162093_ok : checkTreeNode 12 85 13 [1,7,0,5,0,2,12,11,4,6,3] [] [] t162093 = true := by
  decide +kernel
def t162092 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t162092_ok : checkTreeNode 12 85 13 [1,7,0,5,12,2,0,11,4,6,3] [] [] t162092 = true := by
  decide +kernel
def t162091 : CertTree := (.conflictDup 1 4 7 11)
theorem t162091_ok : checkTreeNode 12 85 13 [1,7,12,5,0,2,0,11,4,6,3] [] [] t162091 = true := by
  decide +kernel
def t162090 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t162090_ok : checkTreeNode 12 85 13 [1,7,0,5,0,2,0,11,4,6,3] [12] [] t162090 = true := by
  decide +kernel
def t124100 : CertTree := (.advance 8 10 t162094)
theorem t124100_ok : checkTreeNode 12 85 12 [1,9,0,6,0,2,5,0,4,8,3] [] [] t124100 = true := by
  dsimp only [t124100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162094_ok]
  decide +kernel
def t124099 : CertTree := (.branch false t162090 [(2,t162091),(4,t162092),(6,t162093)])
theorem t124099_ok : checkTreeNode 12 85 12 [1,7,0,5,0,2,0,11,4,6,3] [] [] t124099 = true := by
  dsimp only [t124099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162090_ok,t162091_ok,t162092_ok,t162093_ok]
  decide +kernel
def t124098 : CertTree := (.conflictDup 5 7 8 11)
theorem t124098_ok : checkTreeNode 12 85 12 [1,7,0,5,0,2,11,0,4,6,3] [] [] t124098 = true := by
  decide +kernel
def t124097 : CertTree := (.conflictDup 4 6 8 11)
theorem t124097_ok : checkTreeNode 12 85 12 [1,7,0,5,11,2,0,0,4,6,3] [] [] t124097 = true := by
  decide +kernel
def t124096 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t124096_ok : checkTreeNode 12 85 12 [1,7,11,5,0,2,0,0,4,6,3] [] [] t124096 = true := by
  decide +kernel
def t124095 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t124095_ok : checkTreeNode 12 85 12 [1,7,0,5,0,2,0,0,4,6,3] [11] [] t124095 = true := by
  decide +kernel
def t124094 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t124094_ok : checkTreeNode 12 85 12 [1,6,0,5,0,2,8,11,4,9,3] [] [] t124094 = true := by
  decide +kernel
def t124093 : CertTree := (.conflictDup 3 5 8 11)
theorem t124093_ok : checkTreeNode 12 85 12 [1,6,0,5,11,2,8,0,4,9,3] [] [] t124093 = true := by
  decide +kernel
def t124092 : CertTree := (.conflictDup 2 4 8 11)
theorem t124092_ok : checkTreeNode 12 85 12 [1,6,11,5,0,2,8,0,4,9,3] [] [] t124092 = true := by
  decide +kernel
def t124091 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124091_ok : checkTreeNode 12 85 12 [1,6,0,5,0,2,8,0,4,9,3] [11] [] t124091 = true := by
  decide +kernel
def t87075 : CertTree := (.advance 9 11 t124100)
theorem t87075_ok : checkTreeNode 12 85 11 [1,9,0,6,0,2,5,0,4,8,3] [] [] t87075 = true := by
  dsimp only [t87075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124100_ok]
  decide +kernel
def t87074 : CertTree := (.branch false t124095 [(2,t124096),(4,t124097),(6,t124098),(7,t124099)])
theorem t87074_ok : checkTreeNode 12 85 11 [1,7,0,5,0,2,0,0,4,6,3] [] [] t87074 = true := by
  dsimp only [t87074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124095_ok,t124096_ok,t124097_ok,t124098_ok,t124099_ok]
  decide +kernel
def t87073 : CertTree := (.conflictDup 5 7 8 10)
theorem t87073_ok : checkTreeNode 12 85 11 [1,6,0,5,0,2,10,9,4,8,3] [] [] t87073 = true := by
  decide +kernel
def t87072 : CertTree := (.conflictDup 3 5 8 11)
theorem t87072_ok : checkTreeNode 12 85 11 [1,6,0,5,10,2,0,9,4,8,3] [] [] t87072 = true := by
  decide +kernel
def t87071 : CertTree := (.conflictDup 2 4 8 11)
theorem t87071_ok : checkTreeNode 12 85 11 [1,6,10,5,0,2,0,9,4,8,3] [] [] t87071 = true := by
  decide +kernel
def t87070 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t87070_ok : checkTreeNode 12 85 11 [1,6,0,5,0,2,0,9,4,8,3] [10] [] t87070 = true := by
  decide +kernel
def t87069 : CertTree := (.branch false t124091 [(2,t124092),(4,t124093),(7,t124094)])
theorem t87069_ok : checkTreeNode 12 85 11 [1,6,0,5,0,2,8,0,4,9,3] [] [] t87069 = true := by
  dsimp only [t87069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124091_ok,t124092_ok,t124093_ok,t124094_ok]
  decide +kernel
def t51166 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t51166_ok : checkTreeNode 12 85 10 [1,0,0,6,0,2,5,9,4,8,3] [] [] t51166 = true := by
  decide +kernel
def t51165 : CertTree := (.conflictDup 4 6 9 11)
theorem t51165_ok : checkTreeNode 12 85 10 [1,0,0,6,9,2,5,0,4,8,3] [] [] t51165 = true := by
  decide +kernel
def t51164 : CertTree := (.conflictDup 2 4 8 11)
theorem t51164_ok : checkTreeNode 12 85 10 [1,0,9,6,0,2,5,0,4,8,3] [] [] t51164 = true := by
  decide +kernel
def t51163 : CertTree := (.advance 0 2 t87075)
theorem t51163_ok : checkTreeNode 12 85 10 [1,9,0,6,0,2,5,0,4,8,3] [] [] t51163 = true := by
  dsimp only [t51163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87075_ok]
  decide +kernel
def t51162 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t51162_ok : checkTreeNode 12 85 10 [1,0,0,6,0,2,5,0,4,8,3] [9] [] t51162 = true := by
  decide +kernel
def t51161 : CertTree := (.advance 8 10 t87074)
theorem t51161_ok : checkTreeNode 12 85 10 [1,7,0,5,0,2,0,0,4,6,3] [] [] t51161 = true := by
  dsimp only [t51161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87074_ok]
  decide +kernel
def t51160 : CertTree := (.branch false t87070 [(2,t87071),(4,t87072),(6,t87073)])
theorem t51160_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,0,9,4,8,3] [] [] t51160 = true := by
  dsimp only [t51160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87070_ok,t87071_ok,t87072_ok,t87073_ok]
  decide +kernel
def t51159 : CertTree := (.conflictDup 5 7 9 11)
theorem t51159_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,9,0,4,8,3] [] [] t51159 = true := by
  decide +kernel
def t51158 : CertTree := (.conflictDup 4 6 9 11)
theorem t51158_ok : checkTreeNode 12 85 10 [1,6,0,5,9,2,0,0,4,8,3] [] [] t51158 = true := by
  decide +kernel
def t51157 : CertTree := (.conflictDup 1 3 8 11)
theorem t51157_ok : checkTreeNode 12 85 10 [1,6,9,5,0,2,0,0,4,8,3] [] [] t51157 = true := by
  decide +kernel
def t51156 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t51156_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,0,0,4,8,3] [9] [] t51156 = true := by
  decide +kernel
def t51155 : CertTree := (.conflictDup 7 9 9 11)
theorem t51155_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,0,8,4,9,3] [] [] t51155 = true := by
  decide +kernel
def t51154 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t51154_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,9,8,4,0,3] [] [] t51154 = true := by
  decide +kernel
def t51153 : CertTree := (.dual 10001 [(633,p 0xb96a48b520b94730939441c834618830c2),(126,p 0xb96a48b520992730839439c834618830c2),(887,p 0x5cb52418c6)] [])
theorem t51153_ok : checkTreeNode 12 85 10 [1,6,0,5,9,2,0,8,4,0,3] [] [] t51153 = true := by
  decide +kernel
def t51152 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t51152_ok : checkTreeNode 12 85 10 [1,6,9,5,0,2,0,8,4,0,3] [] [] t51152 = true := by
  decide +kernel
def t51151 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t51151_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,0,8,4,0,3] [9] [] t51151 = true := by
  decide +kernel
def t51150 : CertTree := (.advance 5 7 t87069)
theorem t51150_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,8,0,4,9,3] [] [] t51150 = true := by
  dsimp only [t51150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87069_ok]
  decide +kernel
def t51149 : CertTree := (.dual 10001 [(127,p 0xb96a48b5205a8e2d462a49483c718838c2),(126,p 0xb96a48b5205a8e2d4626394834618830c2),(253,p 0x2e5a922d481e31482c418820c2),(633,p 0x2e5a922d481e314824418820c2),(507,p 0x2e5a9218a50e18c4)] [])
theorem t51149_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,8,9,4,0,3] [] [] t51149 = true := by
  decide +kernel
def t51148 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2),(1111,p 0x5294)] [])
theorem t51148_ok : checkTreeNode 12 85 10 [1,6,0,5,9,2,8,0,4,0,3] [] [] t51148 = true := by
  decide +kernel
def t51147 : CertTree := (.dual 10001 [(1667,p 0x172d4926420e21061e3148),(833,p 0x5cb5249908388418314a)] [])
theorem t51147_ok : checkTreeNode 12 85 10 [1,6,9,5,0,2,8,0,4,0,3] [] [] t51147 = true := by
  decide +kernel
def t51146 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t51146_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,8,0,4,0,3] [9] [] t51146 = true := by
  decide +kernel
def t26804 : CertTree := (.branch false t51162 [(1,t51163),(2,t51164),(4,t51165),(7,t51166)])
theorem t26804_ok : checkTreeNode 12 85 9 [1,0,0,6,0,2,5,0,4,8,3] [] [] t26804 = true := by
  dsimp only [t26804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51162_ok,t51163_ok,t51164_ok,t51165_ok,t51166_ok]
  decide +kernel
def t26803 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t26803_ok : checkTreeNode 12 85 9 [1,0,0,6,0,2,5,8,4,0,3] [] [] t26803 = true := by
  decide +kernel
def t26802 : CertTree := (.dual 9998 [(294,p 0x172d492e5a0e290614828841079a3082),(294,p 0xb96a497290712830941469a3082),(294,p 0x2e5a924c841c38e1882),(294,p 0xb96a48942038e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t26802_ok : checkTreeNode 12 85 9 [1,0,0,6,8,2,5,0,4,0,3] [] [] t26802 = true := by
  decide +kernel
def t26801 : CertTree := (.dual 20 [(1,p 0x172d492a4a0e25061e394818a3122082),(1,p 0x172d492a4a0e25061e314814a3122082),(1,p 0x172d49264a0e25061e314814a3122082),(1,p 0x2d4a0a1082)] [])
theorem t26801_ok : checkTreeNode 12 85 9 [1,0,8,6,0,2,5,0,4,0,3] [] [] t26801 = true := by
  decide +kernel
def t26800 : CertTree := (.dual 10003 [(556,p 0x172d492e4a0e25061e394824418820c2),(1111,p 0x172d49264a0e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t26800_ok : checkTreeNode 12 85 9 [1,8,0,6,0,2,5,0,4,0,3] [] [] t26800 = true := by
  decide +kernel
def t26799 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t26799_ok : checkTreeNode 12 85 9 [1,0,0,6,0,2,5,0,4,0,3] [8] [] t26799 = true := by
  decide +kernel
def t26798 : CertTree := (.dual 10001 [(127,p 0x5cb41c5a0c4cf1c831a3082),(443,p 0x5cb41c5a0c44f1c83122082),(126,p 0x5ca41c4a0c3cf1883122082),(1329,p 0x421034910830e1882)] [])
theorem t26798_ok : checkTreeNode 12 85 9 [1,0,6,0,0,2,5,0,4,8,3] [] [] t26798 = true := by
  decide +kernel
def t26797 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t26797_ok : checkTreeNode 12 85 9 [1,0,6,0,0,2,5,8,4,0,3] [] [] t26797 = true := by
  decide +kernel
def t26796 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t26796_ok : checkTreeNode 12 85 9 [1,0,6,0,8,2,5,0,4,0,3] [] [] t26796 = true := by
  decide +kernel
def t26795 : CertTree := (.dual 20 [(1,p 0x172d492a4a0e25061e394818a3122082),(1,p 0x172d492a4a0e25061e314814a3122082),(1,p 0x172d49264a0e25061e314814a3122082),(1,p 0x2d4a0a1082)] [])
theorem t26795_ok : checkTreeNode 12 85 9 [1,0,6,8,0,2,5,0,4,0,3] [] [] t26795 = true := by
  decide +kernel
def t26794 : CertTree := (.dual 9998 [(135,p 0x172d492e5a0e2d062678e41862083102),(946,p 0x172d49264a0e25061e68841842082102),(405,p 0x5cb52499083884187922106),(406,p 0xb96a4884207922106),(405,p 0xb96a4884206922106)] [])
theorem t26794_ok : checkTreeNode 12 85 9 [1,8,6,0,0,2,5,0,4,0,3] [] [] t26794 = true := by
  decide +kernel
def t26793 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t26793_ok : checkTreeNode 12 85 9 [1,0,6,0,0,2,5,0,4,0,3] [8] [] t26793 = true := by
  decide +kernel
def t26792 : CertTree := (.dual 10002 [(273,p 0x5d72ce614728f1c831a3082),(272,p 0x5d120e60e728d10830e1882),(1182,p 0x54f1ce60e728d10830e1882),(364,p 0x99e39cc10840e1882)] [])
theorem t26792_ok : checkTreeNode 12 85 9 [1,0,6,0,5,2,0,0,4,8,3] [] [] t26792 = true := by
  decide +kernel
def t26791 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d1883122082),(1,p 0x294a0a1082)] [])
theorem t26791_ok : checkTreeNode 12 85 9 [1,0,6,0,5,2,0,8,4,0,3] [] [] t26791 = true := by
  decide +kernel
def t26790 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t26790_ok : checkTreeNode 12 85 9 [1,0,6,0,5,2,8,0,4,0,3] [] [] t26790 = true := by
  decide +kernel
def t26789 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t26789_ok : checkTreeNode 12 85 9 [1,0,6,8,5,2,0,0,4,0,3] [] [] t26789 = true := by
  decide +kernel
def t26788 : CertTree := (.dual 16 [(1,p 0x172d492e992730939478c41862083102),(1,p 0xb96a4933c73982108),(2,p 0xb94a4933c73982108)] [])
theorem t26788_ok : checkTreeNode 12 85 9 [1,8,6,0,5,2,0,0,4,0,3] [] [] t26788 = true := by
  decide +kernel
def t26787 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t26787_ok : checkTreeNode 12 85 9 [1,0,6,0,5,2,0,0,4,0,3] [8] [] t26787 = true := by
  decide +kernel
def t26786 : CertTree := (.advance 9 11 t51161)
theorem t26786_ok : checkTreeNode 12 85 9 [1,7,0,5,0,2,0,0,4,6,3] [] [] t26786 = true := by
  dsimp only [t26786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51161_ok]
  decide +kernel
def t26785 : CertTree := (.branch false t51156 [(2,t51157),(4,t51158),(6,t51159),(7,t51160)])
theorem t26785_ok : checkTreeNode 12 85 9 [1,6,0,5,0,2,0,0,4,8,3] [] [] t26785 = true := by
  dsimp only [t26785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51156_ok,t51157_ok,t51158_ok,t51159_ok,t51160_ok]
  decide +kernel
def t26784 : CertTree := (.branch false t51151 [(2,t51152),(4,t51153),(6,t51154),(9,t51155)])
theorem t26784_ok : checkTreeNode 12 85 9 [1,6,0,5,0,2,0,8,4,0,3] [] [] t26784 = true := by
  dsimp only [t26784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51151_ok,t51152_ok,t51153_ok,t51154_ok,t51155_ok]
  decide +kernel
def t26783 : CertTree := (.branch false t51146 [(2,t51147),(4,t51148),(7,t51149),(9,t51150)])
theorem t26783_ok : checkTreeNode 12 85 9 [1,6,0,5,0,2,8,0,4,0,3] [] [] t26783 = true := by
  dsimp only [t26783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51146_ok,t51147_ok,t51148_ok,t51149_ok,t51150_ok]
  decide +kernel
def t26782 : CertTree := (.dual 9998 [(769,p 0x172d492ea92730939439c834618830c2),(769,p 0xb96a4933c739818c6),(1539,p 0x5294)] [])
theorem t26782_ok : checkTreeNode 12 85 9 [1,6,0,5,8,2,0,0,4,0,3] [] [] t26782 = true := by
  decide +kernel
def t26781 : CertTree := (.dual 9 [(1,p 0x5cb524aa649cc3c62902946),(1,p 0x2e5a924cf1ce61a2948)] [])
theorem t26781_ok : checkTreeNode 12 85 9 [1,6,8,5,0,2,0,0,4,0,3] [] [] t26781 = true := by
  decide +kernel
def t26780 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t26780_ok : checkTreeNode 12 85 9 [1,6,0,5,0,2,0,0,4,0,3] [8] [] t26780 = true := by
  decide +kernel
def t13355 : CertTree := (.dual 4 [(1,p 0x2241cc34629048e1882)] [])
theorem t13355_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,0,7,4,5,3] [] [] t13355 = true := by
  decide +kernel
def t13354 : CertTree := (.conflictDup 5 7 8 10)
theorem t13354_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,7,0,4,5,3] [] [] t13354 = true := by
  decide +kernel
def t13353 : CertTree := (.conflictDup 4 6 8 10)
theorem t13353_ok : checkTreeNode 12 85 8 [1,0,0,6,7,2,0,0,4,5,3] [] [] t13353 = true := by
  decide +kernel
def t13352 : CertTree := (.dual 10000 [(303,p 0x5d324e61e394818a3122082),(606,p 0x5d324e61e314818a3122082),(303,p 0x5d320e61e314818a3122082),(606,p 0x89e39cc18a50e1882),(152,p 0xf1ce60a1082)] [])
theorem t13352_ok : checkTreeNode 12 85 8 [1,0,7,6,0,2,0,0,4,5,3] [] [] t13352 = true := by
  decide +kernel
def t13351 : CertTree := (.conflictDup 0 2 9 11)
theorem t13351_ok : checkTreeNode 12 85 8 [1,7,0,6,0,2,0,0,4,5,3] [] [] t13351 = true := by
  decide +kernel
def t13350 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t13350_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,0,0,4,5,3] [7] [] t13350 = true := by
  decide +kernel
def t13349 : CertTree := (.dual 10000 [(234,p 0x2e59cc3cf1883122082),(351,p 0x2a39cc3cd1483122082),(351,p 0x2639cc3cd14830e1882),(204,p 0x2639cc3cd10830e1882),(410,p 0x1e39cc34b10830e1882),(146,p 0x1e39cc34b10830a1082),(29,p 0x78e730d14840a1082),(1140,p 0xe738b10840a1082)] [])
theorem t13349_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,0,7,4,5,3] [] [] t13349 = true := by
  decide +kernel
def t13348 : CertTree := (.conflictDup 5 7 8 10)
theorem t13348_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,7,0,4,5,3] [] [] t13348 = true := by
  decide +kernel
def t13347 : CertTree := (.conflictDup 4 6 8 10)
theorem t13347_ok : checkTreeNode 12 85 8 [1,0,6,0,7,2,0,0,4,5,3] [] [] t13347 = true := by
  decide +kernel
def t13346 : CertTree := (.dual 10000 [(303,p 0x5d324e61e394818a3122082),(606,p 0x5d324e61e314818a3122082),(303,p 0x5d320e61e314818a3122082),(606,p 0x89e39cc18a50e1882),(152,p 0xf1ce60a1082)] [])
theorem t13346_ok : checkTreeNode 12 85 8 [1,0,6,7,0,2,0,0,4,5,3] [] [] t13346 = true := by
  decide +kernel
def t13345 : CertTree := (.conflictDup 0 2 9 11)
theorem t13345_ok : checkTreeNode 12 85 8 [1,7,6,0,0,2,0,0,4,5,3] [] [] t13345 = true := by
  decide +kernel
def t13344 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t13344_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,0,0,4,5,3] [7] [] t13344 = true := by
  decide +kernel
def t13343 : CertTree := (.branch false t26799 [(1,t26800),(2,t26801),(4,t26802),(7,t26803),(9,t26804)])
theorem t13343_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,5,0,4,0,3] [] [] t13343 = true := by
  dsimp only [t13343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26799_ok,t26800_ok,t26801_ok,t26802_ok,t26803_ok,t26804_ok]
  decide +kernel
def t13342 : CertTree := (.branch false t26793 [(1,t26794),(3,t26795),(4,t26796),(7,t26797),(9,t26798)])
theorem t13342_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,5,0,4,0,3] [] [] t13342 = true := by
  dsimp only [t13342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26793_ok,t26794_ok,t26795_ok,t26796_ok,t26797_ok,t26798_ok]
  decide +kernel
def t13341 : CertTree := (.branch false t26787 [(1,t26788),(3,t26789),(6,t26790),(7,t26791),(9,t26792)])
theorem t13341_ok : checkTreeNode 12 85 8 [1,0,6,0,5,2,0,0,4,0,3] [] [] t13341 = true := by
  dsimp only [t13341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26787_ok,t26788_ok,t26789_ok,t26790_ok,t26791_ok,t26792_ok]
  decide +kernel
def t13340 : CertTree := (.dual 4 [(1,p 0x2241cc34629048e1882)] [])
theorem t13340_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,0,7,4,6,3] [] [] t13340 = true := by
  decide +kernel
def t13339 : CertTree := (.conflictDup 5 7 9 11)
theorem t13339_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,7,0,4,6,3] [] [] t13339 = true := by
  decide +kernel
def t13338 : CertTree := (.conflictDup 4 6 9 11)
theorem t13338_ok : checkTreeNode 12 85 8 [1,0,0,5,7,2,0,0,4,6,3] [] [] t13338 = true := by
  decide +kernel
def t13337 : CertTree := (.dual 10000 [(303,p 0x5d324e61e394818a3122082),(606,p 0x5d324e61e314818a3122082),(303,p 0x5d320e61e314818a3122082),(606,p 0x89e39cc18a50e1882),(152,p 0xf1ce60a1082)] [])
theorem t13337_ok : checkTreeNode 12 85 8 [1,0,7,5,0,2,0,0,4,6,3] [] [] t13337 = true := by
  decide +kernel
def t13336 : CertTree := (.advance 0 2 t26786)
theorem t13336_ok : checkTreeNode 12 85 8 [1,7,0,5,0,2,0,0,4,6,3] [] [] t13336 = true := by
  dsimp only [t13336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26786_ok]
  decide +kernel
def t13335 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t13335_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,0,0,4,6,3] [7] [] t13335 = true := by
  decide +kernel
def t13334 : CertTree := (.dual 10000 [(1071,p 0x5ca41c4a0c3c72906922082),(358,p 0x421034629048a1082),(714,p 0x38a1082),(714,p 0xa1082)] [])
theorem t13334_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,6,0,4,7,3] [] [] t13334 = true := by
  decide +kernel
def t13333 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t13333_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,6,7,4,0,3] [] [] t13333 = true := by
  decide +kernel
def t13332 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283084146962882),(1,p 0x5cb524b9283884185922082),(2,p 0x5cb524b9083884184922082),(3,p 0x2e5a9244841c38e1882),(1,p 0x5a9421080a1082)] [])
theorem t13332_ok : checkTreeNode 12 85 8 [1,0,0,5,7,2,6,0,4,0,3] [] [] t13332 = true := by
  decide +kernel
def t13331 : CertTree := (.dual 10002 [(882,p 0x172d492e4a0e25061e394818a3122082),(294,p 0x172d492e4a0e21061e314814a3122082),(295,p 0x5cb524990838d18a4122082),(588,p 0x1729490a1082)] [])
theorem t13331_ok : checkTreeNode 12 85 8 [1,0,7,5,0,2,6,0,4,0,3] [] [] t13331 = true := by
  decide +kernel
def t13330 : CertTree := (.conflictDup 0 2 5 7)
theorem t13330_ok : checkTreeNode 12 85 8 [1,7,0,5,0,2,6,0,4,0,3] [] [] t13330 = true := by
  decide +kernel
def t13329 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t13329_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,6,0,4,0,3] [7] [] t13329 = true := by
  decide +kernel
def t13328 : CertTree := (.branch false t26780 [(2,t26781),(4,t26782),(6,t26783),(7,t26784),(9,t26785)])
theorem t13328_ok : checkTreeNode 12 85 8 [1,6,0,5,0,2,0,0,4,0,3] [] [] t13328 = true := by
  dsimp only [t13328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26780_ok,t26781_ok,t26782_ok,t26783_ok,t26784_ok,t26785_ok]
  decide +kernel
def t5917 : CertTree := (.dual 100 [(1,p 0x5cb3989a26922082),(9,p 0x4c839879a5922082),(2,p 0x44739869a38e1882),(7,p 0x44739869638e1882),(2,p 0x3c739869638a1082)] [])
theorem t5917_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,6,4,5,3] [] [] t5917 = true := by
  decide +kernel
def t5916 : CertTree := (.conflictDup 5 7 9 11)
theorem t5916_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,6,0,4,5,3] [] [] t5916 = true := by
  decide +kernel
def t5915 : CertTree := (.conflictDup 4 6 9 11)
theorem t5915_ok : checkTreeNode 12 85 7 [1,0,0,0,6,2,0,0,4,5,3] [] [] t5915 = true := by
  decide +kernel
def t5914 : CertTree := (.branch false t13350 [(1,t13351),(2,t13352),(4,t13353),(6,t13354),(7,t13355)])
theorem t5914_ok : checkTreeNode 12 85 7 [1,0,0,6,0,2,0,0,4,5,3] [] [] t5914 = true := by
  dsimp only [t5914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13350_ok,t13351_ok,t13352_ok,t13353_ok,t13354_ok,t13355_ok]
  decide +kernel
def t5913 : CertTree := (.branch false t13344 [(1,t13345),(3,t13346),(4,t13347),(6,t13348),(7,t13349)])
theorem t5913_ok : checkTreeNode 12 85 7 [1,0,6,0,0,2,0,0,4,5,3] [] [] t5913 = true := by
  dsimp only [t5913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13344_ok,t13345_ok,t13346_ok,t13347_ok,t13348_ok,t13349_ok]
  decide +kernel
def t5912 : CertTree := (.dual 10000 [(588,p 0xba649cc3cd24418820c2),(1177,p 0xa9e39cc34b24318818c2),(1764,p 0x113c739869218c6),(1177,p 0x2108)] [])
theorem t5912_ok : checkTreeNode 12 85 7 [1,6,0,0,0,2,0,0,4,5,3] [] [] t5912 = true := by
  decide +kernel
def t5911 : CertTree := (.dual 48 [(2,p 0x175c939889e6962882),(1,p 0x174c839879a5922082),(2,p 0x1744839879a4922082),(3,p 0x1144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t5911_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,0,4,5,3] [6] [] t5911 = true := by
  decide +kernel
def t5910 : CertTree := (.dual 10000 [(714,p 0xb96838b41879e7922082),(179,p 0xb92838941879248e1882),(1518,p 0x69238a1082),(982,p 0x1238a1082)] [])
theorem t5910_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,5,0,4,6,3] [] [] t5910 = true := by
  decide +kernel
def t5909 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c89e6962882),(1,p 0xb96a48b52079a5922082),(2,p 0xb96a48b52079a4922082),(3,p 0x5cb52469638e1882),(1,p 0x16a50b10840a1082)] [])
theorem t5909_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,5,6,4,0,3] [] [] t5909 = true := by
  decide +kernel
def t5908 : CertTree := (.dual 10005 [(327,p 0x2e5a925cb41c5a0c29052279e3882),(390,p 0x2e5a925cb41c520c21051e6922082),(93,p 0x2e5a9221081238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t5908_ok : checkTreeNode 12 85 7 [1,0,0,0,6,2,5,0,4,0,3] [] [] t5908 = true := by
  decide +kernel
def t5907 : CertTree := (.advance 5 7 t13343)
theorem t5907_ok : checkTreeNode 12 85 7 [1,0,0,6,0,2,5,0,4,0,3] [] [] t5907 = true := by
  dsimp only [t5907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13343_ok]
  decide +kernel
def t5906 : CertTree := (.advance 5 7 t13342)
theorem t5906_ok : checkTreeNode 12 85 7 [1,0,6,0,0,2,5,0,4,0,3] [] [] t5906 = true := by
  dsimp only [t5906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13342_ok]
  decide +kernel
def t5905 : CertTree := (.conflictDup 0 2 5 7)
theorem t5905_ok : checkTreeNode 12 85 7 [1,6,0,0,0,2,5,0,4,0,3] [] [] t5905 = true := by
  decide +kernel
def t5904 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t5904_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,5,0,4,0,3] [6] [] t5904 = true := by
  decide +kernel
def t5903 : CertTree := (.dual 10001 [(110,p 0xbae59cc2ce52279a3082),(769,p 0xba239cc1ce51a58e1882),(275,p 0xa9e39cc1ce51a58e1882),(384,p 0xa9e39cc1ce51a38e1882),(330,p 0xa9e39cc1ce51638e1882),(275,p 0x99e39cc1ce51638e1882),(384,p 0x99e39cc1ce51638a1082)] [])
theorem t5903_ok : checkTreeNode 12 85 7 [1,0,0,0,5,2,0,0,4,6,3] [] [] t5903 = true := by
  decide +kernel
def t5902 : CertTree := (.dual 8 [(1,p 0x2e5a922d482649cc20e51a6922082),(1,p 0x2d4a0a1082)] [])
theorem t5902_ok : checkTreeNode 12 85 7 [1,0,0,0,5,2,0,6,4,0,3] [] [] t5902 = true := by
  decide +kernel
def t5901 : CertTree := (.dual 10005 [(327,p 0x2e5a925cb41c5a0c29052279e3882),(390,p 0x2e5a925cb41c520c21051e6922082),(93,p 0x2e5a9221081238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t5901_ok : checkTreeNode 12 85 7 [1,0,0,0,5,2,6,0,4,0,3] [] [] t5901 = true := by
  decide +kernel
def t5900 : CertTree := (.dual 10002 [(386,p 0x2e5a925d72ce612728939069a3082),(296,p 0x2e5a925d324e60e728739069a3082),(363,p 0xb96a4933c739848a1082),(364,p 0xb96a4913c739848a1082),(364,p 0xb96a48842038a1082)] [])
theorem t5900_ok : checkTreeNode 12 85 7 [1,0,0,6,5,2,0,0,4,0,3] [] [] t5900 = true := by
  decide +kernel
def t5899 : CertTree := (.advance 4 6 t13341)
theorem t5899_ok : checkTreeNode 12 85 7 [1,0,6,0,5,2,0,0,4,0,3] [] [] t5899 = true := by
  dsimp only [t5899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13341_ok]
  decide +kernel
def t5898 : CertTree := (.conflictDup 0 2 4 6)
theorem t5898_ok : checkTreeNode 12 85 7 [1,6,0,0,5,2,0,0,4,0,3] [] [] t5898 = true := by
  decide +kernel
def t5897 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc20e51e6962882),(1,p 0x5cb524ba641cc1ce51a5922082),(2,p 0x5cb524ba241cc1ce51a4922082),(3,p 0x2e5a924511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t5897_ok : checkTreeNode 12 85 7 [1,0,0,0,5,2,0,0,4,0,3] [6] [] t5897 = true := by
  decide +kernel
def t5896 : CertTree := (.branch false t13335 [(1,t13336),(2,t13337),(4,t13338),(6,t13339),(7,t13340)])
theorem t5896_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,0,4,6,3] [] [] t5896 = true := by
  dsimp only [t5896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13335_ok,t13336_ok,t13337_ok,t13338_ok,t13339_ok,t13340_ok]
  decide +kernel
def t5895 : CertTree := (.dual 9998 [(270,p 0x2e5a922d482e59cc4c929069a3082),(271,p 0x2e5a922d482641cc3c62905922082),(810,p 0x2e5a922d482641cc3462904922082),(203,p 0xb96a48d18a40a1082)] [])
theorem t5895_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,6,4,0,3] [] [] t5895 = true := by
  decide +kernel
def t5894 : CertTree := (.branch false t13329 [(1,t13330),(2,t13331),(4,t13332),(7,t13333),(9,t13334)])
theorem t5894_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,6,0,4,0,3] [] [] t5894 = true := by
  dsimp only [t5894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13329_ok,t13330_ok,t13331_ok,t13332_ok,t13333_ok,t13334_ok]
  decide +kernel
def t5893 : CertTree := (.dual 10002 [(386,p 0x2e5a925d72ce612728939069a3082),(296,p 0x2e5a925d324e60e728739069a3082),(363,p 0xb96a4933c739848a1082),(364,p 0xb96a4913c739848a1082),(364,p 0xb96a48842038a1082)] [])
theorem t5893_ok : checkTreeNode 12 85 7 [1,0,0,5,6,2,0,0,4,0,3] [] [] t5893 = true := by
  decide +kernel
def t5892 : CertTree := (.dual 16 [(1,p 0x2e5a925d324e61e394818a3122082),(1,p 0x2e5a925d320e61e314814a3122082),(1,p 0x5cb52489e39cc18a50e1882)] [])
theorem t5892_ok : checkTreeNode 12 85 7 [1,0,6,5,0,2,0,0,4,0,3] [] [] t5892 = true := by
  decide +kernel
def t5891 : CertTree := (.advance 0 2 t13328)
theorem t5891_ok : checkTreeNode 12 85 7 [1,6,0,5,0,2,0,0,4,0,3] [] [] t5891 = true := by
  dsimp only [t5891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13328_ok]
  decide +kernel
def t5890 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t5890_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,0,4,0,3] [6] [] t5890 = true := by
  decide +kernel
def t2177 : CertTree := (.dual 48 [(2,p 0x5d75c939889e6962882),(1,p 0x5d74c839879a5922082),(2,p 0x5d744839879a4922082),(3,p 0x5d144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t2177_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,0,0,4,3] [5] [] t2177 = true := by
  decide +kernel
def t2176 : CertTree := (.branch false t5911 [(1,t5912),(2,t5913),(3,t5914),(4,t5915),(6,t5916),(7,t5917)])
theorem t2176_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,0,4,5,3] [] [] t2176 = true := by
  dsimp only [t2176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5911_ok,t5912_ok,t5913_ok,t5914_ok,t5915_ok,t5916_ok,t5917_ok]
  decide +kernel
def t2175 : CertTree := (.dual 10002 [(833,p 0x5cb5245a904c939889a6922082),(834,p 0x5cb5245a9044839869a48e1882)] [])
theorem t2175_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,5,4,0,3] [] [] t2175 = true := by
  decide +kernel
def t2174 : CertTree := (.branch false t5904 [(1,t5905),(2,t5906),(3,t5907),(4,t5908),(7,t5909),(9,t5910)])
theorem t2174_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,5,0,4,0,3] [] [] t2174 = true := by
  dsimp only [t2174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5904_ok,t5905_ok,t5906_ok,t5907_ok,t5908_ok,t5909_ok,t5910_ok]
  decide +kernel
def t2173 : CertTree := (.branch false t5897 [(1,t5898),(2,t5899),(3,t5900),(6,t5901),(7,t5902),(9,t5903)])
theorem t2173_ok : checkTreeNode 12 85 6 [1,0,0,0,5,2,0,0,4,0,3] [] [] t2173 = true := by
  dsimp only [t2173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5897_ok,t5898_ok,t5899_ok,t5900_ok,t5901_ok,t5902_ok,t5903_ok]
  decide +kernel
def t2172 : CertTree := (.branch false t5890 [(1,t5891),(2,t5892),(4,t5893),(6,t5894),(7,t5895),(9,t5896)])
theorem t2172_ok : checkTreeNode 12 85 6 [1,0,0,5,0,2,0,0,4,0,3] [] [] t2172 = true := by
  dsimp only [t2172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5890_ok,t5891_ok,t5892_ok,t5893_ok,t5894_ok,t5895_ok,t5896_ok]
  decide +kernel
end Pure12L85
