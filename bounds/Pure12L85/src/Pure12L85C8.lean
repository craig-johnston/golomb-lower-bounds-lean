import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t121278 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t121278_ok : checkTreeNode 12 85 12 [1,6,0,2,0,8,10,3,11,5,4] [] [] t121278 = true := by
  decide +kernel
def t121277 : CertTree := (.conflictDup 3 5 6 8)
theorem t121277_ok : checkTreeNode 12 85 12 [1,6,0,2,11,8,10,3,0,5,4] [] [] t121277 = true := by
  decide +kernel
def t121276 : CertTree := (.conflictDup 2 4 6 8)
theorem t121276_ok : checkTreeNode 12 85 12 [1,6,11,2,0,8,10,3,0,5,4] [] [] t121276 = true := by
  decide +kernel
def t121275 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121275_ok : checkTreeNode 12 85 12 [1,6,0,2,0,8,10,3,0,5,4] [11] [] t121275 = true := by
  decide +kernel
def t121274 : CertTree := (.conflictDup 3 6 8 11)
theorem t121274_ok : checkTreeNode 12 85 12 [1,6,0,2,10,8,0,3,11,5,4] [] [] t121274 = true := by
  decide +kernel
def t121273 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e2c518828c2)] [])
theorem t121273_ok : checkTreeNode 12 85 12 [1,6,0,2,10,8,11,3,0,5,4] [] [] t121273 = true := by
  decide +kernel
def t121272 : CertTree := (.conflictDup 0 3 4 6)
theorem t121272_ok : checkTreeNode 12 85 12 [1,6,11,2,10,8,0,3,0,5,4] [] [] t121272 = true := by
  decide +kernel
def t121271 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121271_ok : checkTreeNode 12 85 12 [1,6,0,2,10,8,0,3,0,5,4] [11] [] t121271 = true := by
  decide +kernel
def t84294 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t84294_ok : checkTreeNode 12 85 11 [1,6,0,2,0,8,0,3,10,5,4] [] [] t84294 = true := by
  decide +kernel
def t84293 : CertTree := (.branch false t121275 [(2,t121276),(4,t121277),(8,t121278)])
theorem t84293_ok : checkTreeNode 12 85 11 [1,6,0,2,0,8,10,3,0,5,4] [] [] t84293 = true := by
  dsimp only [t84293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121275_ok,t121276_ok,t121277_ok,t121278_ok]
  decide +kernel
def t84292 : CertTree := (.branch false t121271 [(2,t121272),(6,t121273),(8,t121274)])
theorem t84292_ok : checkTreeNode 12 85 11 [1,6,0,2,10,8,0,3,0,5,4] [] [] t84292 = true := by
  dsimp only [t84292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121271_ok,t121272_ok,t121273_ok,t121274_ok]
  decide +kernel
def t84291 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t84291_ok : checkTreeNode 12 85 11 [1,6,10,2,0,8,0,3,0,5,4] [] [] t84291 = true := by
  decide +kernel
def t84290 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84290_ok : checkTreeNode 12 85 11 [1,6,0,2,0,8,0,3,0,5,4] [10] [] t84290 = true := by
  decide +kernel
def t48364 : CertTree := (.branch false t84290 [(2,t84291),(4,t84292),(6,t84293),(8,t84294)])
theorem t48364_ok : checkTreeNode 12 85 10 [1,6,0,2,0,8,0,3,0,5,4] [] [] t48364 = true := by
  dsimp only [t48364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84290_ok,t84291_ok,t84292_ok,t84293_ok,t84294_ok]
  decide +kernel
def t24804 : CertTree := (.dual 9999 [(769,p 0x2689e31482c418820c2),(769,p 0x2689e314824418820c2),(770,p 0x1e6962948)] [])
theorem t24804_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,0,3,8,5,4] [] [] t24804 = true := by
  decide +kernel
def t24803 : CertTree := (.dual 9997 [(588,p 0xb96940b49c9a2414834518828c2),(588,p 0xb96940949c89a31482c418820c2),(589,p 0x318c)] [])
theorem t24803_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,8,3,0,5,4] [] [] t24803 = true := by
  decide +kernel
def t24802 : CertTree := (.advance 9 11 t48364)
theorem t24802_ok : checkTreeNode 12 85 9 [1,6,0,2,0,8,0,3,0,5,4] [] [] t24802 = true := by
  dsimp only [t24802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48364_ok]
  decide +kernel
def t24801 : CertTree := (.dual 5000 [(341,p 0xb9694174c8314418834518828c2),(227,p 0xb96941144631431882c418820c2),(114,p 0x4c94a0318c)] [])
theorem t24801_ok : checkTreeNode 12 85 9 [1,6,0,2,8,0,0,3,0,5,4] [] [] t24801 = true := by
  decide +kernel
def t24800 : CertTree := (.dual 10003 [(1429,p 0x2e5a504d13c62902946),(1428,p 0x79a294a)] [])
theorem t24800_ok : checkTreeNode 12 85 9 [1,6,8,2,0,0,0,3,0,5,4] [] [] t24800 = true := by
  decide +kernel
def t24799 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t24799_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,0,3,0,5,4] [8] [] t24799 = true := by
  decide +kernel
def t12074 : CertTree := (.branch false t24799 [(2,t24800),(4,t24801),(5,t24802),(6,t24803),(8,t24804)])
theorem t12074_ok : checkTreeNode 12 85 8 [1,6,0,2,0,0,0,3,0,5,4] [] [] t12074 = true := by
  dsimp only [t12074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24799_ok,t24800_ok,t24801_ok,t24802_ok,t24803_ok,t24804_ok]
  decide +kernel
def t5027 : CertTree := (.conflictDup 7 9 9 11)
theorem t5027_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,3,6,5,4] [] [] t5027 = true := by
  decide +kernel
def t5026 : CertTree := (.conflictDup 6 8 9 11)
theorem t5026_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,6,3,0,5,4] [] [] t5026 = true := by
  decide +kernel
def t5025 : CertTree := (.dual 9996 [(588,p 0x172d282e49cc4482906962882),(588,p 0x172d282641cc3462905922082),(589,p 0xa1082)] [])
theorem t5025_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,0,3,0,5,4] [] [] t5025 = true := by
  decide +kernel
def t5024 : CertTree := (.dual 9997 [(588,p 0x172d282e99062883106962882),(588,p 0x172d282688c62863105922082),(589,p 0x18c60a1082)] [])
theorem t5024_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,0,3,0,5,4] [] [] t5024 = true := by
  decide +kernel
def t5023 : CertTree := (.dual 40 [(2,p 0x172d282689e314818a3162882),(3,p 0x172d282689e314814a3122082),(1,p 0x1729282289a294814a3122082),(4,p 0x1e318c),(2,p 0x39ce)] [])
theorem t5023_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,0,3,0,5,4] [] [] t5023 = true := by
  decide +kernel
def t5022 : CertTree := (.advance 0 2 t12074)
theorem t5022_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,0,3,0,5,4] [] [] t5022 = true := by
  dsimp only [t5022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12074_ok]
  decide +kernel
def t5021 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t5021_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,3,0,5,4] [6] [] t5021 = true := by
  decide +kernel
def t1774 : CertTree := (.branch false t5021 [(1,t5022),(2,t5023),(4,t5024),(5,t5025),(6,t5026),(8,t5027)])
theorem t1774_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,3,0,5,4] [] [] t1774 = true := by
  dsimp only [t1774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5021_ok,t5022_ok,t5023_ok,t5024_ok,t5025_ok,t5026_ok,t5027_ok]
  decide +kernel
def t1773 : CertTree := (.dual 9998 [(31,p 0x5cb5245a905d75c829069a3082),(32,p 0x5cb5245a905d34c72906962882),(126,p 0x5cb5245a905d34c62905922082),(31,p 0x5cb5245a905d34462905922082),(1069,p 0x5cb5245a904d13c62905922082),(63,p 0x5cb5245a904d134629038e1882),(157,p 0x5cb5245a904cd34529038e1882),(63,p 0x5cb5245a904cd34529038a1082),(535,p 0xd14a50a1082)] [])
theorem t1773_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,3,5,0,4] [] [] t1773 = true := by
  decide +kernel
def t1772 : CertTree := (.dual 10000 [(606,p 0x5d72d281693934482906962882),(303,p 0x5d72d281293913462905922082),(303,p 0x2eb9694113462904922082),(303,p 0x5a9418c60a1082),(455,p 0xb5281084)] [])
theorem t1772_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,5,3,0,0,4] [] [] t1772 = true := by
  decide +kernel
def t1771 : CertTree := (.dual 10000 [(606,p 0x5d72d282e49cc4482906962882),(303,p 0x5d72d282641cc3462905922082),(303,p 0x5d72d282241cc3462904922082),(303,p 0x2d4a0a1082),(455,p 0xb5281084)] [])
theorem t1771_ok : checkTreeNode 12 85 6 [1,0,0,2,0,5,0,3,0,0,4] [] [] t1771 = true := by
  decide +kernel
def t1770 : CertTree := (.dual 400 [(22,p 0x5d72d282e89062883106962882),(2,p 0x5d72d282e88e62873105962882),(18,p 0x5d72d282678e62873105962882),(13,p 0x5cb4a479a318a18c40a1082),(19,p 0xb92948f18c60a1082)] [])
theorem t1770_ok : checkTreeNode 12 85 6 [1,0,0,2,5,0,0,3,0,0,4] [] [] t1770 = true := by
  decide +kernel
def t1769 : CertTree := (.dual 10000 [(606,p 0x5d72d282e9a2414818a3162882),(303,p 0x5d72d282689a314814a3122082),(303,p 0x2eb96941144d18a4122082),(303,p 0x5a9418c60a1082),(455,p 0xb5281084)] [])
theorem t1769_ok : checkTreeNode 12 85 6 [1,0,5,2,0,0,0,3,0,0,4] [] [] t1769 = true := by
  decide +kernel
def t1768 : CertTree := (.dual 9997 [(588,p 0x5d72d282e9a2414834518828c2),(588,p 0x5d72d282689a31482c418820c2),(589,p 0xa528318c),(1176,p 0x5294)] [])
theorem t1768_ok : checkTreeNode 12 85 6 [1,5,0,2,0,0,0,3,0,0,4] [] [] t1768 = true := by
  decide +kernel
def t1767 : CertTree := (.dual 48 [(2,p 0xbae5a505d34472906962882),(1,p 0xbae5a504d13c62905922082),(2,p 0xbae5a504513c62904922082),(3,p 0x2e5a5244f34529038e1882),(1,p 0x5a943cd14a50a1082)] [])
theorem t1767_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,3,0,0,4] [5] [] t1767 = true := by
  decide +kernel
def t471 : CertTree := (.branch false t1767 [(1,t1768),(2,t1769),(4,t1770),(5,t1771),(6,t1772),(8,t1773),(9,t1774)])
theorem t471_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,0,3,0,0,4] [] [] t471 = true := by
  dsimp only [t471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1767_ok,t1768_ok,t1769_ok,t1770_ok,t1771_ok,t1772_ok,t1773_ok,t1774_ok]
  decide +kernel
def t470 : CertTree := (.dual 25 [(1,p 0x172d6a2e5a505d544829069a2882),(2,p 0x172d6a2e5a504d13c62905922082),(2,p 0x2d6b0a1082)] [])
theorem t470_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,0,3,0,4,0] [] [] t470 = true := by
  decide +kernel
def t469 : CertTree := (.dual 10000 [(526,p 0x175cb5245a905533c72905922082),(790,p 0x175cb5245a904cf3c72905922082),(131,p 0x175cb524529044f3462904922082),(132,p 0x2eb96a48f34b14a40a1082),(395,p 0x2e529418c60a1082)] [])
theorem t469_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,0,3,4,0,0] [] [] t469 = true := by
  decide +kernel
def t468 : CertTree := (.dual 25 [(1,p 0x175d72d2816939544829069a2882),(2,p 0x175d72d281293913c62905922082),(2,p 0x17294a0a1082)] [])
theorem t468_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,4,3,0,0,0] [] [] t468 = true := by
  decide +kernel
def t467 : CertTree := (.dual 25 [(1,p 0x175d72d282e51cc44829069a2882),(2,p 0x175d72d282641cc3c62905922082),(2,p 0x17294a0a1082)] [])
theorem t467_ok : checkTreeNode 12 85 5 [1,0,0,2,0,4,0,3,0,0,0] [] [] t467 = true := by
  decide +kernel
def t466 : CertTree := (.dual 25 [(1,p 0x175d72d282ea90628831069a2882),(2,p 0x175d72d282688e62863105922082),(2,p 0x17294a0a1082)] [])
theorem t466_ok : checkTreeNode 12 85 5 [1,0,0,2,4,0,0,3,0,0,0] [] [] t466 = true := by
  decide +kernel
def t465 : CertTree := (.dual 25 [(1,p 0x175d72d282eaa2414818a31a2882),(2,p 0x175d72d282689e314814a3122082),(2,p 0x17294a0a1082)] [])
theorem t465_ok : checkTreeNode 12 85 5 [1,0,4,2,0,0,0,3,0,0,0] [] [] t465 = true := by
  decide +kernel
def t464 : CertTree := (.dual 10003 [(1429,p 0x175d72d282689e39482c418820c2),(1428,p 0x2e5294)] [])
theorem t464_ok : checkTreeNode 12 85 5 [1,4,0,2,0,0,0,3,0,0,0] [] [] t464 = true := by
  decide +kernel
def t463 : CertTree := (.dual 48 [(2,p 0x2ebae5a505d34472906962882),(1,p 0x2ebae5a504d13c62905922082),(2,p 0x2ebae5a504513c62904922082),(3,p 0xbae5a5244f34529038e1882),(1,p 0x2e5a943cd14a50a1082),(15,p 0x5ad6)] [])
theorem t463_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,0,3,0,0,0] [4] [] t463 = true := by
  decide +kernel
def t86 : CertTree := (.branch false t463 [(1,t464),(2,t465),(4,t466),(5,t467),(6,t468),(8,t469),(9,t470),(10,t471)])
theorem t86_ok : checkTreeNode 12 85 4 [1,0,0,2,0,0,0,3,0,0,0] [] [] t86 = true := by
  dsimp only [t86, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t463_ok,t464_ok,t465_ok,t466_ok,t467_ok,t468_ok,t469_ok,t470_ok,t471_ok]
  decide +kernel
end Pure12L85
