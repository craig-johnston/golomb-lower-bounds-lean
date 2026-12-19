import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t185132 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t185132_ok : checkTreeNode 12 85 13 [2,5,0,1,0,11,8,12,4,6,3] [] [] t185132 = true := by
  decide +kernel
def t185131 : CertTree := (.conflictDup 3 5 8 11)
theorem t185131_ok : checkTreeNode 12 85 13 [2,5,0,1,12,11,8,0,4,6,3] [] [] t185131 = true := by
  decide +kernel
def t185130 : CertTree := (.conflictDup 2 4 8 11)
theorem t185130_ok : checkTreeNode 12 85 13 [2,5,12,1,0,11,8,0,4,6,3] [] [] t185130 = true := by
  decide +kernel
def t185129 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185129_ok : checkTreeNode 12 85 13 [2,5,0,1,0,11,8,0,4,6,3] [12] [] t185129 = true := by
  decide +kernel
def t156212 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t156212_ok : checkTreeNode 12 85 12 [2,5,0,1,0,0,8,11,4,6,3] [] [] t156212 = true := by
  decide +kernel
def t156211 : CertTree := (.branch false t185129 [(2,t185130),(4,t185131),(7,t185132)])
theorem t156211_ok : checkTreeNode 12 85 12 [2,5,0,1,0,11,8,0,4,6,3] [] [] t156211 = true := by
  dsimp only [t156211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185129_ok,t185130_ok,t185131_ok,t185132_ok]
  decide +kernel
def t156210 : CertTree := (.dual 8 [(1,p 0x2e520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t156210_ok : checkTreeNode 12 85 12 [2,5,0,1,11,0,8,0,4,6,3] [] [] t156210 = true := by
  decide +kernel
def t156209 : CertTree := (.dual 10000 [(3333,p 0x4c841c7962948),(3334,p 0x1a294a)] [])
theorem t156209_ok : checkTreeNode 12 85 12 [2,5,11,1,0,0,8,0,4,6,3] [] [] t156209 = true := by
  decide +kernel
def t156208 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t156208_ok : checkTreeNode 12 85 12 [2,5,0,1,0,0,8,0,4,6,3] [11] [] t156208 = true := by
  decide +kernel
def t116298 : CertTree := (.branch false t156208 [(2,t156209),(4,t156210),(5,t156211),(7,t156212)])
theorem t116298_ok : checkTreeNode 12 85 11 [2,5,0,1,0,0,8,0,4,6,3] [] [] t116298 = true := by
  dsimp only [t116298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156208_ok,t156209_ok,t156210_ok,t156211_ok,t156212_ok]
  decide +kernel
def t77178 : CertTree := (.conflictDup 6 8 8 11)
theorem t77178_ok : checkTreeNode 12 85 10 [2,6,0,1,0,0,5,9,4,7,3] [] [] t77178 = true := by
  decide +kernel
def t77177 : CertTree := (.conflictDup 5 7 8 11)
theorem t77177_ok : checkTreeNode 12 85 10 [2,6,0,1,0,9,5,0,4,7,3] [] [] t77177 = true := by
  decide +kernel
def t77176 : CertTree := (.conflictDup 3 5 9 11)
theorem t77176_ok : checkTreeNode 12 85 10 [2,6,0,1,9,0,5,0,4,7,3] [] [] t77176 = true := by
  decide +kernel
def t77175 : CertTree := (.conflictDup 2 4 9 11)
theorem t77175_ok : checkTreeNode 12 85 10 [2,6,9,1,0,0,5,0,4,7,3] [] [] t77175 = true := by
  decide +kernel
def t77174 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77174_ok : checkTreeNode 12 85 10 [2,6,0,1,0,0,5,0,4,7,3] [9] [] t77174 = true := by
  decide +kernel
def t77173 : CertTree := (.dual 10003 [(612,p 0x1324e61e39482c418820c2),(817,p 0x1320e61e31482c418820c2),(204,p 0x1ce71a3148)] [])
theorem t77173_ok : checkTreeNode 12 85 10 [2,6,0,1,0,5,0,9,4,7,3] [] [] t77173 = true := by
  decide +kernel
def t77172 : CertTree := (.conflictDup 5 7 8 11)
theorem t77172_ok : checkTreeNode 12 85 10 [2,6,0,1,0,5,9,0,4,7,3] [] [] t77172 = true := by
  decide +kernel
def t77171 : CertTree := (.conflictDup 3 5 9 11)
theorem t77171_ok : checkTreeNode 12 85 10 [2,6,0,1,9,5,0,0,4,7,3] [] [] t77171 = true := by
  decide +kernel
def t77170 : CertTree := (.conflictDup 2 4 9 11)
theorem t77170_ok : checkTreeNode 12 85 10 [2,6,9,1,0,5,0,0,4,7,3] [] [] t77170 = true := by
  decide +kernel
def t77169 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77169_ok : checkTreeNode 12 85 10 [2,6,0,1,0,5,0,0,4,7,3] [9] [] t77169 = true := by
  decide +kernel
def t77168 : CertTree := (.advance 8 10 t116298)
theorem t77168_ok : checkTreeNode 12 85 10 [2,5,0,1,0,0,8,0,4,6,3] [] [] t77168 = true := by
  dsimp only [t77168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116298_ok]
  decide +kernel
def t77167 : CertTree := (.conflictDup 6 8 8 11)
theorem t77167_ok : checkTreeNode 12 85 10 [2,5,0,1,0,0,6,9,4,8,3] [] [] t77167 = true := by
  decide +kernel
def t77166 : CertTree := (.conflictDup 5 7 8 11)
theorem t77166_ok : checkTreeNode 12 85 10 [2,5,0,1,0,9,6,0,4,8,3] [] [] t77166 = true := by
  decide +kernel
def t77165 : CertTree := (.dual 8 [(1,p 0x2e520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t77165_ok : checkTreeNode 12 85 10 [2,5,0,1,9,0,6,0,4,8,3] [] [] t77165 = true := by
  decide +kernel
def t77164 : CertTree := (.conflictDup 1 4 8 11)
theorem t77164_ok : checkTreeNode 12 85 10 [2,5,9,1,0,0,6,0,4,8,3] [] [] t77164 = true := by
  decide +kernel
def t77163 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77163_ok : checkTreeNode 12 85 10 [2,5,0,1,0,0,6,0,4,8,3] [9] [] t77163 = true := by
  decide +kernel
def t77162 : CertTree := (.dual 10003 [(612,p 0x1324e61e39482c418820c2),(817,p 0x1320e61e31482c418820c2),(204,p 0x1ce71a3148)] [])
theorem t77162_ok : checkTreeNode 12 85 10 [2,5,0,1,0,6,0,9,4,8,3] [] [] t77162 = true := by
  decide +kernel
def t77161 : CertTree := (.conflictDup 5 7 8 11)
theorem t77161_ok : checkTreeNode 12 85 10 [2,5,0,1,0,6,9,0,4,8,3] [] [] t77161 = true := by
  decide +kernel
def t77160 : CertTree := (.conflictDup 4 6 8 11)
theorem t77160_ok : checkTreeNode 12 85 10 [2,5,0,1,9,6,0,0,4,8,3] [] [] t77160 = true := by
  decide +kernel
def t77159 : CertTree := (.conflictDup 1 4 8 11)
theorem t77159_ok : checkTreeNode 12 85 10 [2,5,9,1,0,6,0,0,4,8,3] [] [] t77159 = true := by
  decide +kernel
def t77158 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77158_ok : checkTreeNode 12 85 10 [2,5,0,1,0,6,0,0,4,8,3] [9] [] t77158 = true := by
  decide +kernel
def t41757 : CertTree := (.branch false t77174 [(2,t77175),(4,t77176),(5,t77177),(7,t77178)])
theorem t41757_ok : checkTreeNode 12 85 9 [2,6,0,1,0,0,5,0,4,7,3] [] [] t41757 = true := by
  dsimp only [t41757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77174_ok,t77175_ok,t77176_ok,t77177_ok,t77178_ok]
  decide +kernel
def t41756 : CertTree := (.branch false t77169 [(2,t77170),(4,t77171),(6,t77172),(7,t77173)])
theorem t41756_ok : checkTreeNode 12 85 9 [2,6,0,1,0,5,0,0,4,7,3] [] [] t41756 = true := by
  dsimp only [t41756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77169_ok,t77170_ok,t77171_ok,t77172_ok,t77173_ok]
  decide +kernel
def t41755 : CertTree := (.dual 10005 [(455,p 0x2e9a2414834518828c2),(909,p 0x2689a314824418820c2),(454,p 0x6962948)] [])
theorem t41755_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,0,8,4,6,3] [] [] t41755 = true := by
  decide +kernel
def t41754 : CertTree := (.advance 9 11 t77168)
theorem t41754_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,8,0,4,6,3] [] [] t41754 = true := by
  dsimp only [t41754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77168_ok]
  decide +kernel
def t41753 : CertTree := (.dual 10002 [(1667,p 0x5d11ce61a314824418820c2),(1666,p 0x111ce7162948),(3334,p 0x39ce)] [])
theorem t41753_ok : checkTreeNode 12 85 9 [2,5,0,1,0,8,0,0,4,6,3] [] [] t41753 = true := by
  decide +kernel
def t41752 : CertTree := (.conflictDup 3 5 9 11)
theorem t41752_ok : checkTreeNode 12 85 9 [2,5,0,1,8,0,0,0,4,6,3] [] [] t41752 = true := by
  decide +kernel
def t41751 : CertTree := (.conflictDup 2 4 9 11)
theorem t41751_ok : checkTreeNode 12 85 9 [2,5,8,1,0,0,0,0,4,6,3] [] [] t41751 = true := by
  decide +kernel
def t41750 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t41750_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,0,0,4,6,3] [8] [] t41750 = true := by
  decide +kernel
def t41749 : CertTree := (.branch false t77163 [(2,t77164),(4,t77165),(5,t77166),(7,t77167)])
theorem t41749_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,6,0,4,8,3] [] [] t41749 = true := by
  dsimp only [t41749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77163_ok,t77164_ok,t77165_ok,t77166_ok,t77167_ok]
  decide +kernel
def t41748 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t41748_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,6,8,4,0,3] [] [] t41748 = true := by
  decide +kernel
def t41747 : CertTree := (.dual 7 [(1,p 0x172d492e4a0e21061e39482c418820c2)] [])
theorem t41747_ok : checkTreeNode 12 85 9 [2,5,0,1,0,8,6,0,4,0,3] [] [] t41747 = true := by
  decide +kernel
def t41746 : CertTree := (.dual 25 [(1,p 0x172d492e5a0e4c831439882c518828c2),(2,p 0x172d492e4a0e44731439882c518820c2),(2,p 0xb528318c)] [])
theorem t41746_ok : checkTreeNode 12 85 9 [2,5,0,1,8,0,6,0,4,0,3] [] [] t41746 = true := by
  decide +kernel
def t41745 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t41745_ok : checkTreeNode 12 85 9 [2,5,8,1,0,0,6,0,4,0,3] [] [] t41745 = true := by
  decide +kernel
def t41744 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t41744_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,6,0,4,0,3] [8] [] t41744 = true := by
  decide +kernel
def t41743 : CertTree := (.branch false t77158 [(2,t77159),(4,t77160),(6,t77161),(7,t77162)])
theorem t41743_ok : checkTreeNode 12 85 9 [2,5,0,1,0,6,0,0,4,8,3] [] [] t41743 = true := by
  dsimp only [t41743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77158_ok,t77159_ok,t77160_ok,t77161_ok,t77162_ok]
  decide +kernel
def t41742 : CertTree := (.dual 7 [(1,p 0x172d4916a41320e61e39482c418820c2)] [])
theorem t41742_ok : checkTreeNode 12 85 9 [2,5,0,1,0,6,0,8,4,0,3] [] [] t41742 = true := by
  decide +kernel
def t41741 : CertTree := (.dual 7 [(1,p 0x172d492e4a0e21061e39482c418820c2)] [])
theorem t41741_ok : checkTreeNode 12 85 9 [2,5,0,1,0,6,8,0,4,0,3] [] [] t41741 = true := by
  decide +kernel
def t41740 : CertTree := (.dual 9998 [(833,p 0x172d492eb92730839441c834618830c2),(3334,p 0x5294)] [])
theorem t41740_ok : checkTreeNode 12 85 9 [2,5,0,1,8,6,0,0,4,0,3] [] [] t41740 = true := by
  decide +kernel
def t41739 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t41739_ok : checkTreeNode 12 85 9 [2,5,8,1,0,6,0,0,4,0,3] [] [] t41739 = true := by
  decide +kernel
def t41738 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t41738_ok : checkTreeNode 12 85 9 [2,5,0,1,0,6,0,0,4,0,3] [8] [] t41738 = true := by
  decide +kernel
def t20686 : CertTree := (.dual 40 [(1,p 0x2e59cc4c929069a3082),(4,p 0x2641cc3c62905922082)] [])
theorem t20686_ok : checkTreeNode 12 85 8 [2,0,0,1,0,6,0,7,4,5,3] [] [] t20686 = true := by
  decide +kernel
def t20685 : CertTree := (.dual 10 [(1,p 0x5ca41c4a0c3c72906922082),(1,p 0x42102c529048a1082),(1,p 0xa1082)] [])
theorem t20685_ok : checkTreeNode 12 85 8 [2,0,0,1,0,6,7,0,4,5,3] [] [] t20685 = true := by
  decide +kernel
def t20684 : CertTree := (.conflictDup 3 5 9 11)
theorem t20684_ok : checkTreeNode 12 85 8 [2,0,0,1,7,6,0,0,4,5,3] [] [] t20684 = true := by
  decide +kernel
def t20683 : CertTree := (.conflictDup 2 4 9 11)
theorem t20683_ok : checkTreeNode 12 85 8 [2,0,7,1,0,6,0,0,4,5,3] [] [] t20683 = true := by
  decide +kernel
def t20682 : CertTree := (.conflictDup 0 2 8 10)
theorem t20682_ok : checkTreeNode 12 85 8 [2,7,0,1,0,6,0,0,4,5,3] [] [] t20682 = true := by
  decide +kernel
def t20681 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t20681_ok : checkTreeNode 12 85 8 [2,0,0,1,0,6,0,0,4,5,3] [7] [] t20681 = true := by
  decide +kernel
def t20680 : CertTree := (.advance 0 2 t41757)
theorem t20680_ok : checkTreeNode 12 85 8 [2,6,0,1,0,0,5,0,4,7,3] [] [] t20680 = true := by
  dsimp only [t20680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41757_ok]
  decide +kernel
def t20679 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a2414834518828c2),(1,p 0xb96a48a52089a314824418820c2)] [])
theorem t20679_ok : checkTreeNode 12 85 8 [2,6,0,1,0,0,5,7,4,0,3] [] [] t20679 = true := by
  decide +kernel
def t20678 : CertTree := (.dual 7 [(1,p 0x172d492e4a0e21061e39482c418820c2)] [])
theorem t20678_ok : checkTreeNode 12 85 8 [2,6,0,1,0,7,5,0,4,0,3] [] [] t20678 = true := by
  decide +kernel
def t20677 : CertTree := (.conflictDup 0 2 3 5)
theorem t20677_ok : checkTreeNode 12 85 8 [2,6,0,1,7,0,5,0,4,0,3] [] [] t20677 = true := by
  decide +kernel
def t20676 : CertTree := (.conflictDup 0 2 2 4)
theorem t20676_ok : checkTreeNode 12 85 8 [2,6,7,1,0,0,5,0,4,0,3] [] [] t20676 = true := by
  decide +kernel
def t20675 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t20675_ok : checkTreeNode 12 85 8 [2,6,0,1,0,0,5,0,4,0,3] [7] [] t20675 = true := by
  decide +kernel
def t20674 : CertTree := (.dual 40 [(1,p 0x2e59cc4c929069a3082),(4,p 0x2641cc3c62905922082)] [])
theorem t20674_ok : checkTreeNode 12 85 8 [2,0,0,1,0,5,0,7,4,6,3] [] [] t20674 = true := by
  decide +kernel
def t20673 : CertTree := (.dual 10 [(1,p 0x5ca41c4a0c3c72906922082),(1,p 0x42102c529048a1082),(1,p 0xa1082)] [])
theorem t20673_ok : checkTreeNode 12 85 8 [2,0,0,1,0,5,7,0,4,6,3] [] [] t20673 = true := by
  decide +kernel
def t20672 : CertTree := (.conflictDup 3 6 8 11)
theorem t20672_ok : checkTreeNode 12 85 8 [2,0,0,1,7,5,0,0,4,6,3] [] [] t20672 = true := by
  decide +kernel
def t20671 : CertTree := (.dual 10001 [(60,p 0x5d320e61e39481ca3162882),(181,p 0x5d320e61e39481ca3122082),(964,p 0x5d320e61e314814a3122082),(60,p 0x55320e61e314814a3122082),(181,p 0x4d120e61e314814a3122082),(120,p 0x2288e730d14a4122082),(121,p 0x8a239cc14a50e1882)] [])
theorem t20671_ok : checkTreeNode 12 85 8 [2,0,7,1,0,5,0,0,4,6,3] [] [] t20671 = true := by
  decide +kernel
def t20670 : CertTree := (.conflictDup 0 2 9 11)
theorem t20670_ok : checkTreeNode 12 85 8 [2,7,0,1,0,5,0,0,4,6,3] [] [] t20670 = true := by
  decide +kernel
def t20669 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t20669_ok : checkTreeNode 12 85 8 [2,0,0,1,0,5,0,0,4,6,3] [7] [] t20669 = true := by
  decide +kernel
def t20668 : CertTree := (.advance 0 2 t41756)
theorem t20668_ok : checkTreeNode 12 85 8 [2,6,0,1,0,5,0,0,4,7,3] [] [] t20668 = true := by
  dsimp only [t20668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41756_ok]
  decide +kernel
def t20667 : CertTree := (.dual 7 [(1,p 0x172d4916a41320e61e39482c418820c2)] [])
theorem t20667_ok : checkTreeNode 12 85 8 [2,6,0,1,0,5,0,7,4,0,3] [] [] t20667 = true := by
  decide +kernel
def t20666 : CertTree := (.dual 7 [(1,p 0x172d492e4a0e21061e39482c418820c2)] [])
theorem t20666_ok : checkTreeNode 12 85 8 [2,6,0,1,0,5,7,0,4,0,3] [] [] t20666 = true := by
  decide +kernel
def t20665 : CertTree := (.conflictDup 0 2 3 5)
theorem t20665_ok : checkTreeNode 12 85 8 [2,6,0,1,7,5,0,0,4,0,3] [] [] t20665 = true := by
  decide +kernel
def t20664 : CertTree := (.conflictDup 0 2 2 4)
theorem t20664_ok : checkTreeNode 12 85 8 [2,6,7,1,0,5,0,0,4,0,3] [] [] t20664 = true := by
  decide +kernel
def t20663 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t20663_ok : checkTreeNode 12 85 8 [2,6,0,1,0,5,0,0,4,0,3] [7] [] t20663 = true := by
  decide +kernel
def t20662 : CertTree := (.branch false t41750 [(2,t41751),(4,t41752),(5,t41753),(6,t41754),(7,t41755)])
theorem t20662_ok : checkTreeNode 12 85 8 [2,5,0,1,0,0,0,0,4,6,3] [] [] t20662 = true := by
  dsimp only [t20662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41750_ok,t41751_ok,t41752_ok,t41753_ok,t41754_ok,t41755_ok]
  decide +kernel
def t20661 : CertTree := (.branch false t41744 [(2,t41745),(4,t41746),(5,t41747),(7,t41748),(9,t41749)])
theorem t20661_ok : checkTreeNode 12 85 8 [2,5,0,1,0,0,6,0,4,0,3] [] [] t20661 = true := by
  dsimp only [t20661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41744_ok,t41745_ok,t41746_ok,t41747_ok,t41748_ok,t41749_ok]
  decide +kernel
def t20660 : CertTree := (.branch false t41738 [(2,t41739),(4,t41740),(6,t41741),(7,t41742),(9,t41743)])
theorem t20660_ok : checkTreeNode 12 85 8 [2,5,0,1,0,6,0,0,4,0,3] [] [] t20660 = true := by
  dsimp only [t20660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41738_ok,t41739_ok,t41740_ok,t41741_ok,t41742_ok,t41743_ok]
  decide +kernel
def t9638 : CertTree := (.dual 20 [(1,p 0x5d13c62905922082),(2,p 0x3cf34529048a1082),(1,p 0xf34529448a1082),(4,p 0xf34529438a1082),(3,p 0xf34529418c6)] [])
theorem t9638_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,0,6,4,5,3] [] [] t9638 = true := by
  decide +kernel
def t9637 : CertTree := (.dual 16 [(2,p 0xb9483913c72905922082),(1,p 0xf2c529048a1082)] [])
theorem t9637_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,6,0,4,5,3] [] [] t9637 = true := by
  decide +kernel
def t9636 : CertTree := (.branch false t20681 [(1,t20682),(2,t20683),(4,t20684),(6,t20685),(7,t20686)])
theorem t9636_ok : checkTreeNode 12 85 7 [2,0,0,1,0,6,0,0,4,5,3] [] [] t9636 = true := by
  dsimp only [t9636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20681_ok,t20682_ok,t20683_ok,t20684_ok,t20685_ok,t20686_ok]
  decide +kernel
def t9635 : CertTree := (.dual 10002 [(1667,p 0xba678e628631058e1882),(1666,p 0x3c631838a1082)] [])
theorem t9635_ok : checkTreeNode 12 85 7 [2,0,0,1,6,0,0,0,4,5,3] [] [] t9635 = true := by
  decide +kernel
def t9634 : CertTree := (.dual 10002 [(952,p 0xba689e314814a3122082),(477,p 0xba679e294814a3121882),(476,p 0x113cf18a50e1882),(952,p 0x79a294a)] [])
theorem t9634_ok : checkTreeNode 12 85 7 [2,0,6,1,0,0,0,0,4,5,3] [] [] t9634 = true := by
  decide +kernel
def t9633 : CertTree := (.conflictDup 0 2 9 11)
theorem t9633_ok : checkTreeNode 12 85 7 [2,6,0,1,0,0,0,0,4,5,3] [] [] t9633 = true := by
  decide +kernel
def t9632 : CertTree := (.dual 48 [(2,p 0x175d34472906962882),(1,p 0x174d13c62905922082),(2,p 0x174513c62904922082),(3,p 0x1144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t9632_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,0,0,4,5,3] [6] [] t9632 = true := by
  decide +kernel
def t9631 : CertTree := (.dual 16 [(2,p 0xb9483913c72905922082),(1,p 0xf2c529048a1082)] [])
theorem t9631_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,5,0,4,6,3] [] [] t9631 = true := by
  decide +kernel
def t9630 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a3934472906962882),(1,p 0x172d4916a4113c62905922082),(2,p 0x172d4916a4113c62904922082),(3,p 0xb96a48f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t9630_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,5,6,4,0,3] [] [] t9630 = true := by
  decide +kernel
def t9629 : CertTree := (.dual 10003 [(1143,p 0x2e5a925c941c4a0c3c72905922082),(286,p 0x172d4926420e3c72905922082),(1428,p 0xa5281084)] [])
theorem t9629_ok : checkTreeNode 12 85 7 [2,0,0,1,0,6,5,0,4,0,3] [] [] t9629 = true := by
  decide +kernel
def t9628 : CertTree := (.dual 10002 [(531,p 0x2e5a925cb41c99062873106962882),(439,p 0x2e5a925c941c88e62873106962882),(151,p 0xb96a48a42068c628631048a1082),(19,p 0x2e5a9225081a318a18c40a1082),(15,p 0x2e529225081a318a18c40a1082),(19,p 0x2e529221081a318a18c40a1082),(351,p 0x5ca524421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t9628_ok : checkTreeNode 12 85 7 [2,0,0,1,6,0,5,0,4,0,3] [] [] t9628 = true := by
  decide +kernel
def t9627 : CertTree := (.dual 10001 [(60,p 0x2e5a925c941c89e39481ca3162882),(181,p 0x2e5a925c941c89e39481ca3122082),(964,p 0x2e5a925c941c89e314814a3122082),(60,p 0x2e5a9254941c89e314814a3122082),(181,p 0x2e5a924c841c89e314814a3122082),(120,p 0x172d4922420e3cd14a4122082),(121,p 0xb528890838f14a50e1882)] [])
theorem t9627_ok : checkTreeNode 12 85 7 [2,0,6,1,0,0,5,0,4,0,3] [] [] t9627 = true := by
  decide +kernel
def t9626 : CertTree := (.branch false t20675 [(2,t20676),(4,t20677),(5,t20678),(7,t20679),(9,t20680)])
theorem t9626_ok : checkTreeNode 12 85 7 [2,6,0,1,0,0,5,0,4,0,3] [] [] t9626 = true := by
  dsimp only [t9626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20675_ok,t20676_ok,t20677_ok,t20678_ok,t20679_ok,t20680_ok]
  decide +kernel
def t9625 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t9625_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,5,0,4,0,3] [6] [] t9625 = true := by
  decide +kernel
def t9624 : CertTree := (.branch false t20669 [(1,t20670),(2,t20671),(4,t20672),(6,t20673),(7,t20674)])
theorem t9624_ok : checkTreeNode 12 85 7 [2,0,0,1,0,5,0,0,4,6,3] [] [] t9624 = true := by
  dsimp only [t9624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20669_ok,t20670_ok,t20671_ok,t20672_ok,t20673_ok,t20674_ok]
  decide +kernel
def t9623 : CertTree := (.dual 10005 [(34,p 0x2e5a922d482e59cc4c929069a3082),(1208,p 0x2e5a922d482649cc3c62905922082),(134,p 0x2e5a922d482641cc3c62905922082),(201,p 0xb96a48a52039ce34629038a1082),(604,p 0x529414a50a1082)] [])
theorem t9623_ok : checkTreeNode 12 85 7 [2,0,0,1,0,5,0,6,4,0,3] [] [] t9623 = true := by
  decide +kernel
def t9622 : CertTree := (.dual 10003 [(1143,p 0x2e5a925c941c4a0c3c72905922082),(286,p 0x172d4926420e3c72905922082),(1428,p 0xa5281084)] [])
theorem t9622_ok : checkTreeNode 12 85 7 [2,0,0,1,0,5,6,0,4,0,3] [] [] t9622 = true := by
  decide +kernel
def t9621 : CertTree := (.dual 10002 [(531,p 0x2e5a925d724e61072873906962882),(439,p 0x2e5a925d320e60e72873906962882),(151,p 0x2e5a9254739c48a1082),(19,p 0xb96a4931ce70a1082),(15,p 0xb94a4931ce70a1082),(370,p 0xb94a4911ce70a1082),(195,p 0x16a5111ce70a1082),(337,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t9621_ok : checkTreeNode 12 85 7 [2,0,0,1,6,5,0,0,4,0,3] [] [] t9621 = true := by
  decide +kernel
def t9620 : CertTree := (.dual 10001 [(60,p 0x2e5a925d320e61e39481ca3162882),(181,p 0x2e5a925d320e61e39481ca3122082),(964,p 0x2e5a925d320e61e314814a3122082),(60,p 0x2e5a9255320e61e314814a3122082),(181,p 0x2e5a924d120e61e314814a3122082),(120,p 0x172d492288e730d14a4122082),(121,p 0xb5288a239cc14a50e1882)] [])
theorem t9620_ok : checkTreeNode 12 85 7 [2,0,6,1,0,5,0,0,4,0,3] [] [] t9620 = true := by
  decide +kernel
def t9619 : CertTree := (.branch false t20663 [(2,t20664),(4,t20665),(6,t20666),(7,t20667),(9,t20668)])
theorem t9619_ok : checkTreeNode 12 85 7 [2,6,0,1,0,5,0,0,4,0,3] [] [] t9619 = true := by
  dsimp only [t9619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20663_ok,t20664_ok,t20665_ok,t20666_ok,t20667_ok,t20668_ok]
  decide +kernel
def t9618 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t9618_ok : checkTreeNode 12 85 7 [2,0,0,1,0,5,0,0,4,0,3] [6] [] t9618 = true := by
  decide +kernel
def t9617 : CertTree := (.advance 0 2 t20662)
theorem t9617_ok : checkTreeNode 12 85 7 [2,5,0,1,0,0,0,0,4,6,3] [] [] t9617 = true := by
  dsimp only [t9617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20662_ok]
  decide +kernel
def t9616 : CertTree := (.dual 10001 [(263,p 0x2e5a922d482e9a2394834518828c2),(1053,p 0x2e5a922d482689e31482c418820c2),(789,p 0xb52879a294a)] [])
theorem t9616_ok : checkTreeNode 12 85 7 [2,5,0,1,0,0,0,6,4,0,3] [] [] t9616 = true := by
  decide +kernel
def t9615 : CertTree := (.advance 0 2 t20661)
theorem t9615_ok : checkTreeNode 12 85 7 [2,5,0,1,0,0,6,0,4,0,3] [] [] t9615 = true := by
  dsimp only [t9615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20661_ok]
  decide +kernel
def t9614 : CertTree := (.advance 0 2 t20660)
theorem t9614_ok : checkTreeNode 12 85 7 [2,5,0,1,0,6,0,0,4,0,3] [] [] t9614 = true := by
  dsimp only [t9614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20660_ok]
  decide +kernel
def t9613 : CertTree := (.conflictDup 0 2 3 5)
theorem t9613_ok : checkTreeNode 12 85 7 [2,5,0,1,6,0,0,0,4,0,3] [] [] t9613 = true := by
  decide +kernel
def t9612 : CertTree := (.conflictDup 0 2 2 4)
theorem t9612_ok : checkTreeNode 12 85 7 [2,5,6,1,0,0,0,0,4,0,3] [] [] t9612 = true := by
  decide +kernel
def t9611 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t9611_ok : checkTreeNode 12 85 7 [2,5,0,1,0,0,0,0,4,0,3] [6] [] t9611 = true := by
  decide +kernel
def t3840 : CertTree := (.branch false t9632 [(1,t9633),(2,t9634),(4,t9635),(5,t9636),(6,t9637),(7,t9638)])
theorem t3840_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,0,0,4,5,3] [] [] t3840 = true := by
  dsimp only [t3840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9632_ok,t9633_ok,t9634_ok,t9635_ok,t9636_ok,t9637_ok,t9638_ok]
  decide +kernel
def t3839 : CertTree := (.dual 10001 [(229,p 0x5cb5245a905d34c82906962882),(321,p 0x5cb5245a905533c62905922082),(505,p 0x5cb5245a904d13462905922082),(482,p 0x5cb5245a904cf34629048e1882),(550,p 0xd14a50a1082),(92,p 0x14a50a1082)] [])
theorem t3839_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,0,5,4,0,3] [] [] t3839 = true := by
  decide +kernel
def t3838 : CertTree := (.branch false t9625 [(1,t9626),(2,t9627),(4,t9628),(5,t9629),(7,t9630),(9,t9631)])
theorem t3838_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,5,0,4,0,3] [] [] t3838 = true := by
  dsimp only [t3838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9625_ok,t9626_ok,t9627_ok,t9628_ok,t9629_ok,t9630_ok,t9631_ok]
  decide +kernel
def t3837 : CertTree := (.branch false t9618 [(1,t9619),(2,t9620),(4,t9621),(6,t9622),(7,t9623),(9,t9624)])
theorem t3837_ok : checkTreeNode 12 85 6 [2,0,0,1,0,5,0,0,4,0,3] [] [] t3837 = true := by
  dsimp only [t3837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9618_ok,t9619_ok,t9620_ok,t9621_ok,t9622_ok,t9623_ok,t9624_ok]
  decide +kernel
def t3836 : CertTree := (.dual 10002 [(531,p 0x5cb524bae99062873106962882),(439,p 0x5cb524ba688e62873106962882),(151,p 0x5cb524a9e68c628631048a1082),(19,p 0x172d492679a318a18c40a1082),(15,p 0x1729492679a318a18c40a1082),(19,p 0x1729492279a318a18c40a1082),(351,p 0x2e529244f18c60a1082),(195,p 0x5a9444f18c60a1082),(20,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t3836_ok : checkTreeNode 12 85 6 [2,0,0,1,5,0,0,0,4,0,3] [] [] t3836 = true := by
  decide +kernel
def t3835 : CertTree := (.dual 10002 [(294,p 0x5cb524bae99e39481ca3162882),(294,p 0x5cb524ba689e314818a3122082),(588,p 0x5cb524ba689e314814a3122082),(295,p 0x5cb5249a279a294814a3122082),(294,p 0xb96a48f1cc60a1082)] [])
theorem t3835_ok : checkTreeNode 12 85 6 [2,0,5,1,0,0,0,0,4,0,3] [] [] t3835 = true := by
  decide +kernel
def t3834 : CertTree := (.branch false t9611 [(2,t9612),(4,t9613),(5,t9614),(6,t9615),(7,t9616),(9,t9617)])
theorem t3834_ok : checkTreeNode 12 85 6 [2,5,0,1,0,0,0,0,4,0,3] [] [] t3834 = true := by
  dsimp only [t3834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9611_ok,t9612_ok,t9613_ok,t9614_ok,t9615_ok,t9616_ok,t9617_ok]
  decide +kernel
def t3833 : CertTree := (.dual 48 [(2,p 0xb96a4975d34472906962882),(1,p 0xb96a4974d13c62905922082),(2,p 0xb96a4974513c62904922082),(3,p 0xb96a49144f34529038e1882),(1,p 0x16a5113cd14a50a1082)] [])
theorem t3833_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,0,0,4,0,3] [5] [] t3833 = true := by
  decide +kernel
def t1262 : CertTree := (.dual 400 [(22,p 0xbaebae89062883106962882),(2,p 0xbaebae88e62873105962882),(18,p 0xbaeba678e62873105962882),(13,p 0x2eba279a318a18c40a1082),(19,p 0x5d344f18c60a1082)] [])
theorem t1262_ok : checkTreeNode 12 85 5 [3,0,0,1,4,0,0,0,0,0,2] [] [] t1262 = true := by
  decide +kernel
def t1261 : CertTree := (.dual 10001 [(60,p 0xbaeba689e39481ca3162882),(181,p 0xbaeba689e39481ca3122082),(964,p 0xbaeba689e314814a3122082),(60,p 0xbaeaa689e314814a3122082),(181,p 0xbae9a289e314814a3122082),(120,p 0x5d74513cd14a4122082),(121,p 0x174d144f14a50e1882)] [])
theorem t1261_ok : checkTreeNode 12 85 5 [3,0,4,1,0,0,0,0,0,0,2] [] [] t1261 = true := by
  decide +kernel
def t1259 : CertTree := (.dual 48 [(2,p 0x175d75d34472906962882),(1,p 0x175d74d13c62905922082),(2,p 0x175d74513c62904922082),(3,p 0x175d144f34529038e1882),(1,p 0x16a5113cd14a50a1082)] [])
theorem t1259_ok : checkTreeNode 12 85 5 [3,0,0,1,0,0,0,0,0,0,2] [4] [] t1259 = true := by
  decide +kernel
def t1239 : CertTree := (.branch false t3833 [(1,t3834),(2,t3835),(4,t3836),(5,t3837),(6,t3838),(7,t3839),(9,t3840)])
theorem t1239_ok : checkTreeNode 12 85 5 [2,0,0,1,0,0,0,0,4,0,3] [] [] t1239 = true := by
  dsimp only [t1239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3833_ok,t3834_ok,t3835_ok,t3836_ok,t3837_ok,t3838_ok,t3839_ok,t3840_ok]
  decide +kernel
end Pure12L85
