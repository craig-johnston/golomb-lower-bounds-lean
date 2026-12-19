import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198600 : CertTree := (.conflictDup 4 7 7 10)
theorem t198600_ok : checkTreeNode 12 85 14 [2,1,0,9,6,8,10,13,4,7,5] [] [] t198600 = true := by
  decide +kernel
def t198599 : CertTree := (.conflictDup 0 3 8 11)
theorem t198599_ok : checkTreeNode 12 85 14 [2,1,13,9,6,8,10,0,4,7,5] [] [] t198599 = true := by
  decide +kernel
def t198598 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198598_ok : checkTreeNode 12 85 14 [2,1,0,9,6,8,10,0,4,7,5] [13] [] t198598 = true := by
  decide +kernel
def t198597 : CertTree := (.conflictDup 3 6 6 8)
theorem t198597_ok : checkTreeNode 12 85 14 [2,1,0,8,6,9,10,13,4,7,5] [] [] t198597 = true := by
  decide +kernel
def t198596 : CertTree := (.conflictDup 0 3 8 11)
theorem t198596_ok : checkTreeNode 12 85 14 [2,1,13,8,6,9,10,0,4,7,5] [] [] t198596 = true := by
  decide +kernel
def t198595 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198595_ok : checkTreeNode 12 85 14 [2,1,0,8,6,9,10,0,4,7,5] [13] [] t198595 = true := by
  decide +kernel
def t198594 : CertTree := (.conflictDup 3 6 6 9)
theorem t198594_ok : checkTreeNode 12 85 14 [2,1,0,6,9,10,8,13,4,7,5] [] [] t198594 = true := by
  decide +kernel
def t198593 : CertTree := (.conflictDup 0 3 8 11)
theorem t198593_ok : checkTreeNode 12 85 14 [2,1,13,6,9,10,8,0,4,7,5] [] [] t198593 = true := by
  decide +kernel
def t198592 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198592_ok : checkTreeNode 12 85 14 [2,1,0,6,9,10,8,0,4,7,5] [13] [] t198592 = true := by
  decide +kernel
def t198591 : CertTree := (.conflictDup 4 6 7 9)
theorem t198591_ok : checkTreeNode 12 85 14 [2,1,0,6,9,8,10,13,4,7,5] [] [] t198591 = true := by
  decide +kernel
def t198590 : CertTree := (.conflictDup 0 3 8 11)
theorem t198590_ok : checkTreeNode 12 85 14 [2,1,13,6,9,8,10,0,4,7,5] [] [] t198590 = true := by
  decide +kernel
def t198589 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198589_ok : checkTreeNode 12 85 14 [2,1,0,6,9,8,10,0,4,7,5] [13] [] t198589 = true := by
  decide +kernel
def t198588 : CertTree := (.conflictDup 3 6 7 10)
theorem t198588_ok : checkTreeNode 12 85 14 [2,1,0,6,8,10,9,13,4,7,5] [] [] t198588 = true := by
  decide +kernel
def t198587 : CertTree := (.conflictDup 0 3 8 11)
theorem t198587_ok : checkTreeNode 12 85 14 [2,1,13,6,8,10,9,0,4,7,5] [] [] t198587 = true := by
  decide +kernel
def t198586 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198586_ok : checkTreeNode 12 85 14 [2,1,0,6,8,10,9,0,4,7,5] [13] [] t198586 = true := by
  decide +kernel
def t198585 : CertTree := (.conflictDup 4 6 7 9)
theorem t198585_ok : checkTreeNode 12 85 14 [2,1,0,6,8,9,10,13,4,7,5] [] [] t198585 = true := by
  decide +kernel
def t198584 : CertTree := (.conflictDup 0 3 8 11)
theorem t198584_ok : checkTreeNode 12 85 14 [2,1,13,6,8,9,10,0,4,7,5] [] [] t198584 = true := by
  decide +kernel
def t198583 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198583_ok : checkTreeNode 12 85 14 [2,1,0,6,8,9,10,0,4,7,5] [13] [] t198583 = true := by
  decide +kernel
def t179642 : CertTree := (.branch false t198598 [(2,t198599),(7,t198600)])
theorem t179642_ok : checkTreeNode 12 85 13 [2,1,0,9,6,8,10,0,4,7,5] [] [] t179642 = true := by
  dsimp only [t179642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198598_ok,t198599_ok,t198600_ok]
  decide +kernel
def t179641 : CertTree := (.branch false t198595 [(2,t198596),(7,t198597)])
theorem t179641_ok : checkTreeNode 12 85 13 [2,1,0,8,6,9,10,0,4,7,5] [] [] t179641 = true := by
  dsimp only [t179641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198595_ok,t198596_ok,t198597_ok]
  decide +kernel
def t179640 : CertTree := (.branch false t198592 [(2,t198593),(7,t198594)])
theorem t179640_ok : checkTreeNode 12 85 13 [2,1,0,6,9,10,8,0,4,7,5] [] [] t179640 = true := by
  dsimp only [t179640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198592_ok,t198593_ok,t198594_ok]
  decide +kernel
def t179639 : CertTree := (.branch false t198589 [(2,t198590),(7,t198591)])
theorem t179639_ok : checkTreeNode 12 85 13 [2,1,0,6,9,8,10,0,4,7,5] [] [] t179639 = true := by
  dsimp only [t179639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198589_ok,t198590_ok,t198591_ok]
  decide +kernel
def t179638 : CertTree := (.branch false t198586 [(2,t198587),(7,t198588)])
theorem t179638_ok : checkTreeNode 12 85 13 [2,1,0,6,8,10,9,0,4,7,5] [] [] t179638 = true := by
  dsimp only [t179638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198586_ok,t198587_ok,t198588_ok]
  decide +kernel
def t179637 : CertTree := (.branch false t198583 [(2,t198584),(7,t198585)])
theorem t179637_ok : checkTreeNode 12 85 13 [2,1,0,6,8,9,10,0,4,7,5] [] [] t179637 = true := by
  dsimp only [t179637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198583_ok,t198584_ok,t198585_ok]
  decide +kernel
def t147277 : CertTree := (.advance 9 11 t179642)
theorem t147277_ok : checkTreeNode 12 85 12 [2,1,0,9,6,8,10,0,4,7,5] [] [] t147277 = true := by
  dsimp only [t147277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179642_ok]
  decide +kernel
def t147276 : CertTree := (.advance 9 11 t179641)
theorem t147276_ok : checkTreeNode 12 85 12 [2,1,0,8,6,9,10,0,4,7,5] [] [] t147276 = true := by
  dsimp only [t147276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179641_ok]
  decide +kernel
def t147275 : CertTree := (.advance 9 11 t179640)
theorem t147275_ok : checkTreeNode 12 85 12 [2,1,0,6,9,10,8,0,4,7,5] [] [] t147275 = true := by
  dsimp only [t147275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179640_ok]
  decide +kernel
def t147274 : CertTree := (.advance 9 11 t179639)
theorem t147274_ok : checkTreeNode 12 85 12 [2,1,0,6,9,8,10,0,4,7,5] [] [] t147274 = true := by
  dsimp only [t147274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179639_ok]
  decide +kernel
def t147273 : CertTree := (.advance 9 11 t179638)
theorem t147273_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,9,0,4,7,5] [] [] t147273 = true := by
  dsimp only [t147273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179638_ok]
  decide +kernel
def t147272 : CertTree := (.advance 9 11 t179637)
theorem t147272_ok : checkTreeNode 12 85 12 [2,1,0,6,8,9,10,0,4,7,5] [] [] t147272 = true := by
  dsimp only [t147272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179637_ok]
  decide +kernel
def t147271 : CertTree := (.conflictDup 5 7 7 9)
theorem t147271_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,8,11,4,9,5] [] [] t147271 = true := by
  decide +kernel
def t147270 : CertTree := (.conflictDup 0 3 9 11)
theorem t147270_ok : checkTreeNode 12 85 12 [2,1,11,6,10,7,8,0,4,9,5] [] [] t147270 = true := by
  decide +kernel
def t147269 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t147269_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,8,0,4,9,5] [11] [] t147269 = true := by
  decide +kernel
def t107982 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t107982_ok : checkTreeNode 12 85 11 [2,1,0,0,6,9,8,10,4,7,5] [] [] t107982 = true := by
  decide +kernel
def t107981 : CertTree := (.conflictDup 3 5 8 11)
theorem t107981_ok : checkTreeNode 12 85 11 [2,1,0,10,6,9,8,0,4,7,5] [] [] t107981 = true := by
  decide +kernel
def t107980 : CertTree := (.conflictDup 1 3 8 10)
theorem t107980_ok : checkTreeNode 12 85 11 [2,1,10,0,6,9,8,0,4,7,5] [] [] t107980 = true := by
  decide +kernel
def t107979 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t107979_ok : checkTreeNode 12 85 11 [2,1,0,0,6,9,8,0,4,7,5] [10] [] t107979 = true := by
  decide +kernel
def t107978 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t107978_ok : checkTreeNode 12 85 11 [2,1,0,9,6,0,8,10,4,7,5] [] [] t107978 = true := by
  decide +kernel
def t107977 : CertTree := (.conflictDup 4 6 8 11)
theorem t107977_ok : checkTreeNode 12 85 11 [2,1,0,9,6,10,8,0,4,7,5] [] [] t107977 = true := by
  decide +kernel
def t107976 : CertTree := (.conflictDup 1 3 8 10)
theorem t107976_ok : checkTreeNode 12 85 11 [2,1,10,9,6,0,8,0,4,7,5] [] [] t107976 = true := by
  decide +kernel
def t107975 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107975_ok : checkTreeNode 12 85 11 [2,1,0,9,6,0,8,0,4,7,5] [10] [] t107975 = true := by
  decide +kernel
def t107974 : CertTree := (.conflictDup 4 6 7 9)
theorem t107974_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,9,10,4,7,5] [] [] t107974 = true := by
  decide +kernel
def t107973 : CertTree := (.conflictDup 3 5 8 11)
theorem t107973_ok : checkTreeNode 12 85 11 [2,1,0,10,6,8,9,0,4,7,5] [] [] t107973 = true := by
  decide +kernel
def t107972 : CertTree := (.conflictDup 1 3 8 10)
theorem t107972_ok : checkTreeNode 12 85 11 [2,1,10,0,6,8,9,0,4,7,5] [] [] t107972 = true := by
  decide +kernel
def t107971 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t107971_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,9,0,4,7,5] [10] [] t107971 = true := by
  decide +kernel
def t107970 : CertTree := (.conflictDup 4 6 7 9)
theorem t107970_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,0,10,4,7,5] [] [] t107970 = true := by
  decide +kernel
def t107969 : CertTree := (.advance 8 10 t147277)
theorem t107969_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,10,0,4,7,5] [] [] t107969 = true := by
  dsimp only [t107969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147277_ok]
  decide +kernel
def t107968 : CertTree := (.conflictDup 1 3 8 10)
theorem t107968_ok : checkTreeNode 12 85 11 [2,1,10,9,6,8,0,0,4,7,5] [] [] t107968 = true := by
  decide +kernel
def t107967 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t107967_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,0,0,4,7,5] [10] [] t107967 = true := by
  decide +kernel
def t107966 : CertTree := (.conflictDup 3 5 7 9)
theorem t107966_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,9,10,4,7,5] [] [] t107966 = true := by
  decide +kernel
def t107965 : CertTree := (.conflictDup 4 6 8 11)
theorem t107965_ok : checkTreeNode 12 85 11 [2,1,0,8,6,10,9,0,4,7,5] [] [] t107965 = true := by
  decide +kernel
def t107964 : CertTree := (.conflictDup 1 3 8 10)
theorem t107964_ok : checkTreeNode 12 85 11 [2,1,10,8,6,0,9,0,4,7,5] [] [] t107964 = true := by
  decide +kernel
def t107963 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107963_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,9,0,4,7,5] [10] [] t107963 = true := by
  decide +kernel
def t107962 : CertTree := (.conflictDup 3 5 7 9)
theorem t107962_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,0,10,4,7,5] [] [] t107962 = true := by
  decide +kernel
def t107961 : CertTree := (.advance 8 10 t147276)
theorem t107961_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,10,0,4,7,5] [] [] t107961 = true := by
  dsimp only [t107961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147276_ok]
  decide +kernel
def t107960 : CertTree := (.conflictDup 1 3 8 10)
theorem t107960_ok : checkTreeNode 12 85 11 [2,1,10,8,6,9,0,0,4,7,5] [] [] t107960 = true := by
  decide +kernel
def t107959 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t107959_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,0,0,4,7,5] [10] [] t107959 = true := by
  decide +kernel
def t107958 : CertTree := (.conflictDup 6 8 8 11)
theorem t107958_ok : checkTreeNode 12 85 11 [2,1,0,0,6,9,7,10,4,8,5] [] [] t107958 = true := by
  decide +kernel
def t107957 : CertTree := (.conflictDup 3 5 5 7)
theorem t107957_ok : checkTreeNode 12 85 11 [2,1,0,10,6,9,7,0,4,8,5] [] [] t107957 = true := by
  decide +kernel
def t107956 : CertTree := (.conflictDup 0 3 9 11)
theorem t107956_ok : checkTreeNode 12 85 11 [2,1,10,0,6,9,7,0,4,8,5] [] [] t107956 = true := by
  decide +kernel
def t107955 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t107955_ok : checkTreeNode 12 85 11 [2,1,0,0,6,9,7,0,4,8,5] [10] [] t107955 = true := by
  decide +kernel
def t107954 : CertTree := (.conflictDup 6 8 8 11)
theorem t107954_ok : checkTreeNode 12 85 11 [2,1,0,9,6,0,7,10,4,8,5] [] [] t107954 = true := by
  decide +kernel
def t107953 : CertTree := (.conflictDup 5 7 8 11)
theorem t107953_ok : checkTreeNode 12 85 11 [2,1,0,9,6,10,7,0,4,8,5] [] [] t107953 = true := by
  decide +kernel
def t107952 : CertTree := (.conflictDup 0 3 9 11)
theorem t107952_ok : checkTreeNode 12 85 11 [2,1,10,9,6,0,7,0,4,8,5] [] [] t107952 = true := by
  decide +kernel
def t107951 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107951_ok : checkTreeNode 12 85 11 [2,1,0,9,6,0,7,0,4,8,5] [10] [] t107951 = true := by
  decide +kernel
def t107950 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t107950_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,8,10,4,7,5] [] [] t107950 = true := by
  decide +kernel
def t107949 : CertTree := (.conflictDup 3 5 8 11)
theorem t107949_ok : checkTreeNode 12 85 11 [2,1,0,6,10,9,8,0,4,7,5] [] [] t107949 = true := by
  decide +kernel
def t107948 : CertTree := (.conflictDup 2 4 8 11)
theorem t107948_ok : checkTreeNode 12 85 11 [2,1,10,6,0,9,8,0,4,7,5] [] [] t107948 = true := by
  decide +kernel
def t107947 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107947_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,8,0,4,7,5] [10] [] t107947 = true := by
  decide +kernel
def t107946 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t107946_ok : checkTreeNode 12 85 11 [2,1,0,6,9,0,8,10,4,7,5] [] [] t107946 = true := by
  decide +kernel
def t107945 : CertTree := (.advance 8 10 t147275)
theorem t107945_ok : checkTreeNode 12 85 11 [2,1,0,6,9,10,8,0,4,7,5] [] [] t107945 = true := by
  dsimp only [t107945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147275_ok]
  decide +kernel
def t107944 : CertTree := (.conflictDup 2 4 8 11)
theorem t107944_ok : checkTreeNode 12 85 11 [2,1,10,6,9,0,8,0,4,7,5] [] [] t107944 = true := by
  decide +kernel
def t107943 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107943_ok : checkTreeNode 12 85 11 [2,1,0,6,9,0,8,0,4,7,5] [10] [] t107943 = true := by
  decide +kernel
def t107942 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t107942_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,9,10,4,7,5] [] [] t107942 = true := by
  decide +kernel
def t107941 : CertTree := (.conflictDup 3 5 8 11)
theorem t107941_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,9,0,4,7,5] [] [] t107941 = true := by
  decide +kernel
def t107940 : CertTree := (.conflictDup 2 4 8 11)
theorem t107940_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,9,0,4,7,5] [] [] t107940 = true := by
  decide +kernel
def t107939 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107939_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,9,0,4,7,5] [10] [] t107939 = true := by
  decide +kernel
def t107938 : CertTree := (.dual 10002 [(1667,p 0x4c739839ca24418820c2),(1666,p 0x39ce)] [])
theorem t107938_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,0,10,4,7,5] [] [] t107938 = true := by
  decide +kernel
def t107937 : CertTree := (.advance 8 10 t147274)
theorem t107937_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,10,0,4,7,5] [] [] t107937 = true := by
  dsimp only [t107937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147274_ok]
  decide +kernel
def t107936 : CertTree := (.conflictDup 2 4 8 11)
theorem t107936_ok : checkTreeNode 12 85 11 [2,1,10,6,9,8,0,0,4,7,5] [] [] t107936 = true := by
  decide +kernel
def t107935 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t107935_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,0,0,4,7,5] [10] [] t107935 = true := by
  decide +kernel
def t107934 : CertTree := (.conflictDup 3 5 7 9)
theorem t107934_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,9,10,4,7,5] [] [] t107934 = true := by
  decide +kernel
def t107933 : CertTree := (.advance 8 10 t147273)
theorem t107933_ok : checkTreeNode 12 85 11 [2,1,0,6,8,10,9,0,4,7,5] [] [] t107933 = true := by
  dsimp only [t107933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147273_ok]
  decide +kernel
def t107932 : CertTree := (.conflictDup 2 4 8 11)
theorem t107932_ok : checkTreeNode 12 85 11 [2,1,10,6,8,0,9,0,4,7,5] [] [] t107932 = true := by
  decide +kernel
def t107931 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107931_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,9,0,4,7,5] [10] [] t107931 = true := by
  decide +kernel
def t107930 : CertTree := (.conflictDup 3 5 7 9)
theorem t107930_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,0,10,4,7,5] [] [] t107930 = true := by
  decide +kernel
def t107929 : CertTree := (.advance 8 10 t147272)
theorem t107929_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,10,0,4,7,5] [] [] t107929 = true := by
  dsimp only [t107929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147272_ok]
  decide +kernel
def t107928 : CertTree := (.conflictDup 2 4 8 11)
theorem t107928_ok : checkTreeNode 12 85 11 [2,1,10,6,8,9,0,0,4,7,5] [] [] t107928 = true := by
  decide +kernel
def t107927 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t107927_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,0,0,4,7,5] [10] [] t107927 = true := by
  decide +kernel
def t107926 : CertTree := (.conflictDup 6 8 8 11)
theorem t107926_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,7,10,4,8,5] [] [] t107926 = true := by
  decide +kernel
def t107925 : CertTree := (.conflictDup 3 5 5 7)
theorem t107925_ok : checkTreeNode 12 85 11 [2,1,0,6,10,9,7,0,4,8,5] [] [] t107925 = true := by
  decide +kernel
def t107924 : CertTree := (.conflictDup 0 3 9 11)
theorem t107924_ok : checkTreeNode 12 85 11 [2,1,10,6,0,9,7,0,4,8,5] [] [] t107924 = true := by
  decide +kernel
def t107923 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107923_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,7,0,4,8,5] [10] [] t107923 = true := by
  decide +kernel
def t107922 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t107922_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,9,10,4,8,5] [] [] t107922 = true := by
  decide +kernel
def t107921 : CertTree := (.conflictDup 4 6 8 11)
theorem t107921_ok : checkTreeNode 12 85 11 [2,1,0,6,10,7,9,0,4,8,5] [] [] t107921 = true := by
  decide +kernel
def t107920 : CertTree := (.conflictDup 0 3 9 11)
theorem t107920_ok : checkTreeNode 12 85 11 [2,1,10,6,0,7,9,0,4,8,5] [] [] t107920 = true := by
  decide +kernel
def t107919 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107919_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,9,0,4,8,5] [10] [] t107919 = true := by
  decide +kernel
def t107918 : CertTree := (.conflictDup 3 6 7 10)
theorem t107918_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,0,10,4,8,5] [] [] t107918 = true := by
  decide +kernel
def t107917 : CertTree := (.conflictDup 5 7 8 11)
theorem t107917_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,10,0,4,8,5] [] [] t107917 = true := by
  decide +kernel
def t107916 : CertTree := (.conflictDup 0 3 9 11)
theorem t107916_ok : checkTreeNode 12 85 11 [2,1,10,6,9,7,0,0,4,8,5] [] [] t107916 = true := by
  decide +kernel
def t107915 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t107915_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,0,0,4,8,5] [10] [] t107915 = true := by
  decide +kernel
def t107914 : CertTree := (.conflictDup 7 9 9 11)
theorem t107914_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,8,10,4,9,5] [] [] t107914 = true := by
  decide +kernel
def t107913 : CertTree := (.branch false t147269 [(2,t147270),(7,t147271)])
theorem t107913_ok : checkTreeNode 12 85 11 [2,1,0,6,10,7,8,0,4,9,5] [] [] t107913 = true := by
  dsimp only [t107913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147269_ok,t147270_ok,t147271_ok]
  decide +kernel
def t107912 : CertTree := (.conflictDup 0 3 8 10)
theorem t107912_ok : checkTreeNode 12 85 11 [2,1,10,6,0,7,8,0,4,9,5] [] [] t107912 = true := by
  decide +kernel
def t107911 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107911_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,8,0,4,9,5] [10] [] t107911 = true := by
  decide +kernel
def t69995 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69995_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,8,9,4,7,5] [] [] t69995 = true := by
  decide +kernel
def t69994 : CertTree := (.branch false t107979 [(2,t107980),(3,t107981),(7,t107982)])
theorem t69994_ok : checkTreeNode 12 85 10 [2,1,0,0,6,9,8,0,4,7,5] [] [] t69994 = true := by
  dsimp only [t69994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107979_ok,t107980_ok,t107981_ok,t107982_ok]
  decide +kernel
def t69993 : CertTree := (.branch false t107975 [(2,t107976),(5,t107977),(7,t107978)])
theorem t69993_ok : checkTreeNode 12 85 10 [2,1,0,9,6,0,8,0,4,7,5] [] [] t69993 = true := by
  dsimp only [t69993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107975_ok,t107976_ok,t107977_ok,t107978_ok]
  decide +kernel
def t69992 : CertTree := (.conflictDup 0 3 9 11)
theorem t69992_ok : checkTreeNode 12 85 10 [2,1,9,0,6,0,8,0,4,7,5] [] [] t69992 = true := by
  decide +kernel
def t69991 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69991_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,8,0,4,7,5] [9] [] t69991 = true := by
  decide +kernel
def t69990 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t69990_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,9,4,7,5] [] [] t69990 = true := by
  decide +kernel
def t69989 : CertTree := (.branch false t107971 [(2,t107972),(3,t107973),(7,t107974)])
theorem t69989_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,9,0,4,7,5] [] [] t69989 = true := by
  dsimp only [t69989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107971_ok,t107972_ok,t107973_ok,t107974_ok]
  decide +kernel
def t69988 : CertTree := (.branch false t107967 [(2,t107968),(6,t107969),(7,t107970)])
theorem t69988_ok : checkTreeNode 12 85 10 [2,1,0,9,6,8,0,0,4,7,5] [] [] t69988 = true := by
  dsimp only [t69988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107967_ok,t107968_ok,t107969_ok,t107970_ok]
  decide +kernel
def t69987 : CertTree := (.conflictDup 0 3 9 11)
theorem t69987_ok : checkTreeNode 12 85 10 [2,1,9,0,6,8,0,0,4,7,5] [] [] t69987 = true := by
  decide +kernel
def t69986 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t69986_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,0,4,7,5] [9] [] t69986 = true := by
  decide +kernel
def t69985 : CertTree := (.dual 10000 [(3333,p 0x89a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t69985_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,0,9,4,7,5] [] [] t69985 = true := by
  decide +kernel
def t69984 : CertTree := (.branch false t107963 [(2,t107964),(5,t107965),(7,t107966)])
theorem t69984_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,9,0,4,7,5] [] [] t69984 = true := by
  dsimp only [t69984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107963_ok,t107964_ok,t107965_ok,t107966_ok]
  decide +kernel
def t69983 : CertTree := (.branch false t107959 [(2,t107960),(6,t107961),(7,t107962)])
theorem t69983_ok : checkTreeNode 12 85 10 [2,1,0,8,6,9,0,0,4,7,5] [] [] t69983 = true := by
  dsimp only [t69983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107959_ok,t107960_ok,t107961_ok,t107962_ok]
  decide +kernel
def t69982 : CertTree := (.conflictDup 0 3 9 11)
theorem t69982_ok : checkTreeNode 12 85 10 [2,1,9,8,6,0,0,0,4,7,5] [] [] t69982 = true := by
  decide +kernel
def t69981 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t69981_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,0,0,4,7,5] [9] [] t69981 = true := by
  decide +kernel
def t69980 : CertTree := (.conflictDup 7 9 9 11)
theorem t69980_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,7,9,4,8,5] [] [] t69980 = true := by
  decide +kernel
def t69979 : CertTree := (.branch false t107955 [(2,t107956),(3,t107957),(7,t107958)])
theorem t69979_ok : checkTreeNode 12 85 10 [2,1,0,0,6,9,7,0,4,8,5] [] [] t69979 = true := by
  dsimp only [t69979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107955_ok,t107956_ok,t107957_ok,t107958_ok]
  decide +kernel
def t69978 : CertTree := (.branch false t107951 [(2,t107952),(5,t107953),(7,t107954)])
theorem t69978_ok : checkTreeNode 12 85 10 [2,1,0,9,6,0,7,0,4,8,5] [] [] t69978 = true := by
  dsimp only [t69978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107951_ok,t107952_ok,t107953_ok,t107954_ok]
  decide +kernel
def t69977 : CertTree := (.conflictDup 0 3 8 10)
theorem t69977_ok : checkTreeNode 12 85 10 [2,1,9,0,6,0,7,0,4,8,5] [] [] t69977 = true := by
  decide +kernel
def t69976 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69976_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,7,0,4,8,5] [9] [] t69976 = true := by
  decide +kernel
def t69975 : CertTree := (.conflictDup 4 6 9 11)
theorem t69975_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,7,0,4,9,5] [] [] t69975 = true := by
  decide +kernel
def t69974 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t69974_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,7,9,4,0,5] [] [] t69974 = true := by
  decide +kernel
def t69973 : CertTree := (.conflictDup 3 5 5 7)
theorem t69973_ok : checkTreeNode 12 85 10 [2,1,0,9,6,8,7,0,4,0,5] [] [] t69973 = true := by
  decide +kernel
def t69972 : CertTree := (.dual 16 [(1,p 0xb96a4972d0712830941478e41862083102),(2,p 0xb96a4894202108)] [])
theorem t69972_ok : checkTreeNode 12 85 10 [2,1,9,0,6,8,7,0,4,0,5] [] [] t69972 = true := by
  decide +kernel
def t69971 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t69971_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,7,0,4,0,5] [9] [] t69971 = true := by
  decide +kernel
def t69970 : CertTree := (.conflictDup 4 6 8 10)
theorem t69970_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,0,8,4,9,5] [] [] t69970 = true := by
  decide +kernel
def t69969 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t69969_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,9,8,4,0,5] [] [] t69969 = true := by
  decide +kernel
def t69968 : CertTree := (.dual 10004 [(385,p 0xb96a48b520b94730939441c834618830c2),(769,p 0x5cb5245a904c839839ca2c418820c2)] [])
theorem t69968_ok : checkTreeNode 12 85 10 [2,1,0,9,6,7,0,8,4,0,5] [] [] t69968 = true := by
  decide +kernel
def t69967 : CertTree := (.conflictDup 0 3 7 9)
theorem t69967_ok : checkTreeNode 12 85 10 [2,1,9,0,6,7,0,8,4,0,5] [] [] t69967 = true := by
  decide +kernel
def t69966 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t69966_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,0,8,4,0,5] [9] [] t69966 = true := by
  decide +kernel
def t69965 : CertTree := (.conflictDup 4 6 8 10)
theorem t69965_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,8,0,4,9,5] [] [] t69965 = true := by
  decide +kernel
def t69964 : CertTree := (.conflictDup 4 6 7 9)
theorem t69964_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,8,9,4,0,5] [] [] t69964 = true := by
  decide +kernel
def t69963 : CertTree := (.conflictDup 3 5 5 7)
theorem t69963_ok : checkTreeNode 12 85 10 [2,1,0,9,6,7,8,0,4,0,5] [] [] t69963 = true := by
  decide +kernel
def t69962 : CertTree := (.dual 16 [(1,p 0xb96a4972d0712830941478e41862083102),(2,p 0xb96a4894202108)] [])
theorem t69962_ok : checkTreeNode 12 85 10 [2,1,9,0,6,7,8,0,4,0,5] [] [] t69962 = true := by
  decide +kernel
def t69961 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t69961_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,8,0,4,0,5] [9] [] t69961 = true := by
  decide +kernel
def t69960 : CertTree := (.conflictDup 3 5 9 11)
theorem t69960_ok : checkTreeNode 12 85 10 [2,1,0,8,6,7,0,0,4,9,5] [] [] t69960 = true := by
  decide +kernel
def t69959 : CertTree := (.conflictDup 4 6 7 9)
theorem t69959_ok : checkTreeNode 12 85 10 [2,1,0,8,6,7,0,9,4,0,5] [] [] t69959 = true := by
  decide +kernel
def t69958 : CertTree := (.dual 10000 [(455,p 0x5cb524b9683894184a0a34618830c2),(454,p 0x5cb524b948389418420a34518828c2)] [])
theorem t69958_ok : checkTreeNode 12 85 10 [2,1,0,8,6,7,9,0,4,0,5] [] [] t69958 = true := by
  decide +kernel
def t69957 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t69957_ok : checkTreeNode 12 85 10 [2,1,9,8,6,7,0,0,4,0,5] [] [] t69957 = true := by
  decide +kernel
def t69956 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t69956_ok : checkTreeNode 12 85 10 [2,1,0,8,6,7,0,0,4,0,5] [9] [] t69956 = true := by
  decide +kernel
def t69955 : CertTree := (.conflictDup 4 6 9 11)
theorem t69955_ok : checkTreeNode 12 85 10 [2,1,0,7,6,8,0,0,4,9,5] [] [] t69955 = true := by
  decide +kernel
def t69954 : CertTree := (.conflictDup 3 5 7 9)
theorem t69954_ok : checkTreeNode 12 85 10 [2,1,0,7,6,8,0,9,4,0,5] [] [] t69954 = true := by
  decide +kernel
def t69953 : CertTree := (.dual 10003 [(526,p 0x5cb524b968389418420a34518828c2),(527,p 0x2e5a925c941c4a0c2c518828c2)] [])
theorem t69953_ok : checkTreeNode 12 85 10 [2,1,0,7,6,8,9,0,4,0,5] [] [] t69953 = true := by
  decide +kernel
def t69952 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t69952_ok : checkTreeNode 12 85 10 [2,1,9,7,6,8,0,0,4,0,5] [] [] t69952 = true := by
  decide +kernel
def t69951 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t69951_ok : checkTreeNode 12 85 10 [2,1,0,7,6,8,0,0,4,0,5] [9] [] t69951 = true := by
  decide +kernel
def t69950 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t69950_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,8,9,4,7,5] [] [] t69950 = true := by
  decide +kernel
def t69949 : CertTree := (.branch false t107947 [(2,t107948),(4,t107949),(7,t107950)])
theorem t69949_ok : checkTreeNode 12 85 10 [2,1,0,6,0,9,8,0,4,7,5] [] [] t69949 = true := by
  dsimp only [t69949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107947_ok,t107948_ok,t107949_ok,t107950_ok]
  decide +kernel
def t69948 : CertTree := (.branch false t107943 [(2,t107944),(5,t107945),(7,t107946)])
theorem t69948_ok : checkTreeNode 12 85 10 [2,1,0,6,9,0,8,0,4,7,5] [] [] t69948 = true := by
  dsimp only [t69948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107943_ok,t107944_ok,t107945_ok,t107946_ok]
  decide +kernel
def t69947 : CertTree := (.conflictDup 0 3 9 11)
theorem t69947_ok : checkTreeNode 12 85 10 [2,1,9,6,0,0,8,0,4,7,5] [] [] t69947 = true := by
  decide +kernel
def t69946 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t69946_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,8,0,4,7,5] [9] [] t69946 = true := by
  decide +kernel
def t69945 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t69945_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,0,9,4,7,5] [] [] t69945 = true := by
  decide +kernel
def t69944 : CertTree := (.branch false t107939 [(2,t107940),(4,t107941),(7,t107942)])
theorem t69944_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,9,0,4,7,5] [] [] t69944 = true := by
  dsimp only [t69944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107939_ok,t107940_ok,t107941_ok,t107942_ok]
  decide +kernel
def t69943 : CertTree := (.branch false t107935 [(2,t107936),(6,t107937),(7,t107938)])
theorem t69943_ok : checkTreeNode 12 85 10 [2,1,0,6,9,8,0,0,4,7,5] [] [] t69943 = true := by
  dsimp only [t69943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107935_ok,t107936_ok,t107937_ok,t107938_ok]
  decide +kernel
def t69942 : CertTree := (.conflictDup 0 3 9 11)
theorem t69942_ok : checkTreeNode 12 85 10 [2,1,9,6,0,8,0,0,4,7,5] [] [] t69942 = true := by
  decide +kernel
def t69941 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69941_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,0,0,4,7,5] [9] [] t69941 = true := by
  decide +kernel
def t69940 : CertTree := (.dual 10003 [(1429,p 0x1344731431882c418820c2),(1428,p 0x1e318c)] [])
theorem t69940_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,0,9,4,7,5] [] [] t69940 = true := by
  decide +kernel
def t69939 : CertTree := (.branch false t107931 [(2,t107932),(5,t107933),(7,t107934)])
theorem t69939_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,9,0,4,7,5] [] [] t69939 = true := by
  dsimp only [t69939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107931_ok,t107932_ok,t107933_ok,t107934_ok]
  decide +kernel
def t69938 : CertTree := (.branch false t107927 [(2,t107928),(6,t107929),(7,t107930)])
theorem t69938_ok : checkTreeNode 12 85 10 [2,1,0,6,8,9,0,0,4,7,5] [] [] t69938 = true := by
  dsimp only [t69938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107927_ok,t107928_ok,t107929_ok,t107930_ok]
  decide +kernel
def t69937 : CertTree := (.conflictDup 0 3 9 11)
theorem t69937_ok : checkTreeNode 12 85 10 [2,1,9,6,8,0,0,0,4,7,5] [] [] t69937 = true := by
  decide +kernel
def t69936 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t69936_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,0,0,4,7,5] [9] [] t69936 = true := by
  decide +kernel
def t69935 : CertTree := (.conflictDup 7 9 9 11)
theorem t69935_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,7,9,4,8,5] [] [] t69935 = true := by
  decide +kernel
def t69934 : CertTree := (.branch false t107923 [(2,t107924),(4,t107925),(7,t107926)])
theorem t69934_ok : checkTreeNode 12 85 10 [2,1,0,6,0,9,7,0,4,8,5] [] [] t69934 = true := by
  dsimp only [t69934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107923_ok,t107924_ok,t107925_ok,t107926_ok]
  decide +kernel
def t69933 : CertTree := (.dual 9 [(1,p 0x2e520e4c731439882c518828c2)] [])
theorem t69933_ok : checkTreeNode 12 85 10 [2,1,0,6,9,0,7,0,4,8,5] [] [] t69933 = true := by
  decide +kernel
def t69932 : CertTree := (.conflictDup 0 3 8 10)
theorem t69932_ok : checkTreeNode 12 85 10 [2,1,9,6,0,0,7,0,4,8,5] [] [] t69932 = true := by
  decide +kernel
def t69931 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t69931_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,7,0,4,8,5] [9] [] t69931 = true := by
  decide +kernel
def t69930 : CertTree := (.conflictDup 7 9 9 11)
theorem t69930_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,0,9,4,8,5] [] [] t69930 = true := by
  decide +kernel
def t69929 : CertTree := (.branch false t107919 [(2,t107920),(4,t107921),(7,t107922)])
theorem t69929_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,9,0,4,8,5] [] [] t69929 = true := by
  dsimp only [t69929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107919_ok,t107920_ok,t107921_ok,t107922_ok]
  decide +kernel
def t69928 : CertTree := (.branch false t107915 [(2,t107916),(6,t107917),(7,t107918)])
theorem t69928_ok : checkTreeNode 12 85 10 [2,1,0,6,9,7,0,0,4,8,5] [] [] t69928 = true := by
  dsimp only [t69928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107915_ok,t107916_ok,t107917_ok,t107918_ok]
  decide +kernel
def t69927 : CertTree := (.conflictDup 0 3 8 10)
theorem t69927_ok : checkTreeNode 12 85 10 [2,1,9,6,0,7,0,0,4,8,5] [] [] t69927 = true := by
  decide +kernel
def t69926 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69926_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,0,0,4,8,5] [9] [] t69926 = true := by
  decide +kernel
def t69925 : CertTree := (.branch false t107911 [(2,t107912),(4,t107913),(7,t107914)])
theorem t69925_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,8,0,4,9,5] [] [] t69925 = true := by
  dsimp only [t69925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107911_ok,t107912_ok,t107913_ok,t107914_ok]
  decide +kernel
def t69924 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t69924_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,8,9,4,0,5] [] [] t69924 = true := by
  decide +kernel
def t69923 : CertTree := (.conflictDup 3 5 5 7)
theorem t69923_ok : checkTreeNode 12 85 10 [2,1,0,6,9,7,8,0,4,0,5] [] [] t69923 = true := by
  decide +kernel
def t69922 : CertTree := (.conflictDup 2 4 5 7)
theorem t69922_ok : checkTreeNode 12 85 10 [2,1,9,6,0,7,8,0,4,0,5] [] [] t69922 = true := by
  decide +kernel
def t69921 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t69921_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,8,0,4,0,5] [9] [] t69921 = true := by
  decide +kernel
def t69920 : CertTree := (.conflictDup 3 5 9 11)
theorem t69920_ok : checkTreeNode 12 85 10 [2,1,0,6,8,7,0,0,4,9,5] [] [] t69920 = true := by
  decide +kernel
def t69919 : CertTree := (.dual 17 [(1,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2)] [])
theorem t69919_ok : checkTreeNode 12 85 10 [2,1,0,6,8,7,0,9,4,0,5] [] [] t69919 = true := by
  decide +kernel
def t69918 : CertTree := (.dual 10003 [(526,p 0x5cb524b968389418420a34518828c2),(527,p 0x2e5a925c941c4a0c2c518828c2)] [])
theorem t69918_ok : checkTreeNode 12 85 10 [2,1,0,6,8,7,9,0,4,0,5] [] [] t69918 = true := by
  decide +kernel
def t69917 : CertTree := (.conflictDup 2 4 4 6)
theorem t69917_ok : checkTreeNode 12 85 10 [2,1,9,6,8,7,0,0,4,0,5] [] [] t69917 = true := by
  decide +kernel
def t69916 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t69916_ok : checkTreeNode 12 85 10 [2,1,0,6,8,7,0,0,4,0,5] [9] [] t69916 = true := by
  decide +kernel
def t37533 : CertTree := (.conflictDup 7 9 9 11)
theorem t37533_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,8,4,7,5] [] [] t37533 = true := by
  decide +kernel
def t37532 : CertTree := (.branch false t69991 [(2,t69992),(3,t69993),(5,t69994),(7,t69995)])
theorem t37532_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,8,0,4,7,5] [] [] t37532 = true := by
  dsimp only [t37532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69991_ok,t69992_ok,t69993_ok,t69994_ok,t69995_ok]
  decide +kernel
def t37531 : CertTree := (.branch false t69986 [(2,t69987),(3,t69988),(6,t69989),(7,t69990)])
theorem t37531_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,0,0,4,7,5] [] [] t37531 = true := by
  dsimp only [t37531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69986_ok,t69987_ok,t69988_ok,t69989_ok,t69990_ok]
  decide +kernel
def t37530 : CertTree := (.branch false t69981 [(2,t69982),(5,t69983),(6,t69984),(7,t69985)])
theorem t37530_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,0,0,4,7,5] [] [] t37530 = true := by
  dsimp only [t37530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69981_ok,t69982_ok,t69983_ok,t69984_ok,t69985_ok]
  decide +kernel
def t37529 : CertTree := (.conflictDup 0 3 8 10)
theorem t37529_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,0,0,4,7,5] [] [] t37529 = true := by
  decide +kernel
def t37528 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t37528_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,0,4,7,5] [8] [] t37528 = true := by
  decide +kernel
def t37527 : CertTree := (.branch false t69976 [(2,t69977),(3,t69978),(5,t69979),(7,t69980)])
theorem t37527_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,0,4,8,5] [] [] t37527 = true := by
  dsimp only [t37527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69976_ok,t69977_ok,t69978_ok,t69979_ok,t69980_ok]
  decide +kernel
def t37526 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t37526_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,8,4,0,5] [] [] t37526 = true := by
  decide +kernel
def t37525 : CertTree := (.branch false t69971 [(2,t69972),(3,t69973),(7,t69974),(9,t69975)])
theorem t37525_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,7,0,4,0,5] [] [] t37525 = true := by
  dsimp only [t37525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69971_ok,t69972_ok,t69973_ok,t69974_ok,t69975_ok]
  decide +kernel
def t37524 : CertTree := (.dual 9 [(1,p 0x172d492e520e4c731439882c518828c2),(1,p 0xa528318c)] [])
theorem t37524_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,7,0,4,0,5] [] [] t37524 = true := by
  decide +kernel
def t37523 : CertTree := (.dual 40 [(1,p 0x172d492e5a0e4c931468a41852082902),(6,p 0x172d49264a0e3c731458841842082102),(1,p 0x172d49264a0e3c63142108),(4,p 0xa528318c)] [])
theorem t37523_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,7,0,4,0,5] [] [] t37523 = true := by
  decide +kernel
def t37522 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t37522_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,0,4,0,5] [8] [] t37522 = true := by
  decide +kernel
def t37521 : CertTree := (.conflictDup 4 6 9 11)
theorem t37521_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,0,4,8,5] [] [] t37521 = true := by
  decide +kernel
def t37520 : CertTree := (.branch false t69966 [(2,t69967),(3,t69968),(6,t69969),(9,t69970)])
theorem t37520_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,8,4,0,5] [] [] t37520 = true := by
  dsimp only [t37520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69966_ok,t69967_ok,t69968_ok,t69969_ok,t69970_ok]
  decide +kernel
def t37519 : CertTree := (.branch false t69961 [(2,t69962),(3,t69963),(7,t69964),(9,t69965)])
theorem t37519_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,8,0,4,0,5] [] [] t37519 = true := by
  dsimp only [t37519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69961_ok,t69962_ok,t69963_ok,t69964_ok,t69965_ok]
  decide +kernel
def t37518 : CertTree := (.branch false t69956 [(2,t69957),(6,t69958),(7,t69959),(9,t69960)])
theorem t37518_ok : checkTreeNode 12 85 9 [2,1,0,8,6,7,0,0,4,0,5] [] [] t37518 = true := by
  dsimp only [t37518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69956_ok,t69957_ok,t69958_ok,t69959_ok,t69960_ok]
  decide +kernel
def t37517 : CertTree := (.dual 10001 [(370,p 0x172d492ea92730939478c41862083102),(371,p 0x172d492a990730739468a41852082902),(1852,p 0xb94a4933c73982108)] [])
theorem t37517_ok : checkTreeNode 12 85 9 [2,1,8,0,6,7,0,0,4,0,5] [] [] t37517 = true := by
  decide +kernel
def t37516 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t37516_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,0,4,0,5] [8] [] t37516 = true := by
  decide +kernel
def t37515 : CertTree := (.conflictDup 3 5 9 11)
theorem t37515_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,0,4,8,5] [] [] t37515 = true := by
  decide +kernel
def t37514 : CertTree := (.dual 16 [(1,p 0x172d4916a4154c831439882c518828c2),(1,p 0x172d4916a41344731431882c418820c2),(1,p 0xa528318c)] [])
theorem t37514_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,8,4,0,5] [] [] t37514 = true := by
  decide +kernel
def t37513 : CertTree := (.dual 9 [(1,p 0x172d492e520e4c731439882c518828c2),(1,p 0xa528318c)] [])
theorem t37513_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,8,0,4,0,5] [] [] t37513 = true := by
  decide +kernel
def t37512 : CertTree := (.branch false t69951 [(2,t69952),(6,t69953),(7,t69954),(9,t69955)])
theorem t37512_ok : checkTreeNode 12 85 9 [2,1,0,7,6,8,0,0,4,0,5] [] [] t37512 = true := by
  dsimp only [t37512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69951_ok,t69952_ok,t69953_ok,t69954_ok,t69955_ok]
  decide +kernel
def t37511 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t37511_ok : checkTreeNode 12 85 9 [2,1,8,7,6,0,0,0,4,0,5] [] [] t37511 = true := by
  decide +kernel
def t37510 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t37510_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,0,4,0,5] [8] [] t37510 = true := by
  decide +kernel
def t37509 : CertTree := (.conflictDup 7 9 9 11)
theorem t37509_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,8,4,7,5] [] [] t37509 = true := by
  decide +kernel
def t37508 : CertTree := (.branch false t69946 [(2,t69947),(4,t69948),(5,t69949),(7,t69950)])
theorem t37508_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,8,0,4,7,5] [] [] t37508 = true := by
  dsimp only [t37508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69946_ok,t69947_ok,t69948_ok,t69949_ok,t69950_ok]
  decide +kernel
def t37507 : CertTree := (.branch false t69941 [(2,t69942),(4,t69943),(6,t69944),(7,t69945)])
theorem t37507_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,0,0,4,7,5] [] [] t37507 = true := by
  dsimp only [t37507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69941_ok,t69942_ok,t69943_ok,t69944_ok,t69945_ok]
  decide +kernel
def t37506 : CertTree := (.branch false t69936 [(2,t69937),(5,t69938),(6,t69939),(7,t69940)])
theorem t37506_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,0,0,4,7,5] [] [] t37506 = true := by
  dsimp only [t37506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69936_ok,t69937_ok,t69938_ok,t69939_ok,t69940_ok]
  decide +kernel
def t37505 : CertTree := (.conflictDup 0 3 8 10)
theorem t37505_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,0,0,4,7,5] [] [] t37505 = true := by
  decide +kernel
def t37504 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t37504_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,0,4,7,5] [8] [] t37504 = true := by
  decide +kernel
def t37503 : CertTree := (.branch false t69931 [(2,t69932),(4,t69933),(5,t69934),(7,t69935)])
theorem t37503_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,0,4,8,5] [] [] t37503 = true := by
  dsimp only [t37503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69931_ok,t69932_ok,t69933_ok,t69934_ok,t69935_ok]
  decide +kernel
def t37502 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t37502_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,8,4,0,5] [] [] t37502 = true := by
  decide +kernel
def t37501 : CertTree := (.dual 9 [(1,p 0x172d492e520e25061e39482c518828c2)] [])
theorem t37501_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,7,0,4,0,5] [] [] t37501 = true := by
  decide +kernel
def t37500 : CertTree := (.dual 9 [(1,p 0x172d492e520e4c731439882c518828c2),(1,p 0xa528318c)] [])
theorem t37500_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,7,0,4,0,5] [] [] t37500 = true := by
  decide +kernel
def t37499 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t37499_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,7,0,4,0,5] [] [] t37499 = true := by
  decide +kernel
def t37498 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t37498_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,0,4,0,5] [8] [] t37498 = true := by
  decide +kernel
def t37497 : CertTree := (.branch false t69926 [(2,t69927),(4,t69928),(6,t69929),(7,t69930)])
theorem t37497_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,0,4,8,5] [] [] t37497 = true := by
  dsimp only [t37497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69926_ok,t69927_ok,t69928_ok,t69929_ok,t69930_ok]
  decide +kernel
def t37496 : CertTree := (.dual 9997 [(208,p 0x172d4916a41728e626414834618830c2),(834,p 0x172d4916a41320e61e314824418820c2),(416,p 0x172d4916a41120e61e314824418820c2),(625,p 0xa528294a)] [])
theorem t37496_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,8,4,0,5] [] [] t37496 = true := by
  decide +kernel
def t37495 : CertTree := (.branch false t69921 [(2,t69922),(4,t69923),(7,t69924),(9,t69925)])
theorem t37495_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,8,0,4,0,5] [] [] t37495 = true := by
  dsimp only [t37495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69921_ok,t69922_ok,t69923_ok,t69924_ok,t69925_ok]
  decide +kernel
def t37494 : CertTree := (.branch false t69916 [(2,t69917),(6,t69918),(7,t69919),(9,t69920)])
theorem t37494_ok : checkTreeNode 12 85 9 [2,1,0,6,8,7,0,0,4,0,5] [] [] t37494 = true := by
  dsimp only [t37494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69916_ok,t69917_ok,t69918_ok,t69919_ok,t69920_ok]
  decide +kernel
def t37493 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t37493_ok : checkTreeNode 12 85 9 [2,1,8,6,0,7,0,0,4,0,5] [] [] t37493 = true := by
  decide +kernel
def t37492 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t37492_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,0,4,0,5] [8] [] t37492 = true := by
  decide +kernel
def t37491 : CertTree := (.conflictDup 3 5 9 11)
theorem t37491_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,0,4,8,5] [] [] t37491 = true := by
  decide +kernel
def t37490 : CertTree := (.dual 17 [(1,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2)] [])
theorem t37490_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,8,4,0,5] [] [] t37490 = true := by
  decide +kernel
def t37489 : CertTree := (.dual 9 [(1,p 0x172d492e520e4c731439882c518828c2),(1,p 0xa528318c)] [])
theorem t37489_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,8,0,4,0,5] [] [] t37489 = true := by
  decide +kernel
def t37488 : CertTree := (.dual 9 [(1,p 0x172d492ea92730739439c82c518828c2)] [])
theorem t37488_ok : checkTreeNode 12 85 9 [2,1,0,6,7,8,0,0,4,0,5] [] [] t37488 = true := by
  decide +kernel
def t37487 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t37487_ok : checkTreeNode 12 85 9 [2,1,8,6,7,0,0,0,4,0,5] [] [] t37487 = true := by
  decide +kernel
def t37486 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t37486_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,0,4,0,5] [8] [] t37486 = true := by
  decide +kernel
def t18888 : CertTree := (.branch false t37528 [(2,t37529),(3,t37530),(5,t37531),(6,t37532),(7,t37533)])
theorem t18888_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,0,4,7,5] [] [] t18888 = true := by
  dsimp only [t18888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37528_ok,t37529_ok,t37530_ok,t37531_ok,t37532_ok,t37533_ok]
  decide +kernel
def t18887 : CertTree := (.dual 6 [(1,p 0x2e5a922d482688e628d24418820c2)] [])
theorem t18887_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,7,4,0,5] [] [] t18887 = true := by
  decide +kernel
def t18886 : CertTree := (.branch false t37522 [(2,t37523),(3,t37524),(5,t37525),(7,t37526),(9,t37527)])
theorem t18886_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,7,0,4,0,5] [] [] t18886 = true := by
  dsimp only [t18886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37522_ok,t37523_ok,t37524_ok,t37525_ok,t37526_ok,t37527_ok]
  decide +kernel
def t18885 : CertTree := (.branch false t37516 [(2,t37517),(3,t37518),(6,t37519),(7,t37520),(9,t37521)])
theorem t18885_ok : checkTreeNode 12 85 8 [2,1,0,0,6,7,0,0,4,0,5] [] [] t18885 = true := by
  dsimp only [t18885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37516_ok,t37517_ok,t37518_ok,t37519_ok,t37520_ok,t37521_ok]
  decide +kernel
def t18884 : CertTree := (.branch false t37510 [(2,t37511),(5,t37512),(6,t37513),(7,t37514),(9,t37515)])
theorem t18884_ok : checkTreeNode 12 85 8 [2,1,0,7,6,0,0,0,4,0,5] [] [] t18884 = true := by
  dsimp only [t18884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37510_ok,t37511_ok,t37512_ok,t37513_ok,t37514_ok,t37515_ok]
  decide +kernel
def t18883 : CertTree := (.dual 10 [(1,p 0x2e5a9255344731468a41852082902),(1,p 0x16a5113c63182108),(3,p 0xa52889e318c)] [])
theorem t18883_ok : checkTreeNode 12 85 8 [2,1,7,0,6,0,0,0,4,0,5] [] [] t18883 = true := by
  decide +kernel
def t18882 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t18882_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,0,4,0,5] [7] [] t18882 = true := by
  decide +kernel
def t18881 : CertTree := (.branch false t37504 [(2,t37505),(4,t37506),(5,t37507),(6,t37508),(7,t37509)])
theorem t18881_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,0,4,7,5] [] [] t18881 = true := by
  dsimp only [t18881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37504_ok,t37505_ok,t37506_ok,t37507_ok,t37508_ok,t37509_ok]
  decide +kernel
def t18880 : CertTree := (.dual 10004 [(455,p 0x2e5a922d482a9a239482c518828c2),(454,p 0x2e5a922d482689e31482c418820c2),(455,p 0x2e5a922d482689e314824418820c2),(454,p 0x294a1a294a)] [])
theorem t18880_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,7,4,0,5] [] [] t18880 = true := by
  decide +kernel
def t18879 : CertTree := (.branch false t37498 [(2,t37499),(4,t37500),(5,t37501),(7,t37502),(9,t37503)])
theorem t18879_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,7,0,4,0,5] [] [] t18879 = true := by
  dsimp only [t18879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37498_ok,t37499_ok,t37500_ok,t37501_ok,t37502_ok,t37503_ok]
  decide +kernel
def t18878 : CertTree := (.branch false t37492 [(2,t37493),(4,t37494),(6,t37495),(7,t37496),(9,t37497)])
theorem t18878_ok : checkTreeNode 12 85 8 [2,1,0,6,0,7,0,0,4,0,5] [] [] t18878 = true := by
  dsimp only [t18878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37492_ok,t37493_ok,t37494_ok,t37495_ok,t37496_ok,t37497_ok]
  decide +kernel
def t18877 : CertTree := (.branch false t37486 [(2,t37487),(5,t37488),(6,t37489),(7,t37490),(9,t37491)])
theorem t18877_ok : checkTreeNode 12 85 8 [2,1,0,6,7,0,0,0,4,0,5] [] [] t18877 = true := by
  dsimp only [t18877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37486_ok,t37487_ok,t37488_ok,t37489_ok,t37490_ok,t37491_ok]
  decide +kernel
def t18876 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t18876_ok : checkTreeNode 12 85 8 [2,1,7,6,0,0,0,0,4,0,5] [] [] t18876 = true := by
  decide +kernel
def t18875 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t18875_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,0,4,0,5] [7] [] t18875 = true := by
  decide +kernel
def t8791 : CertTree := (.branch false t18882 [(2,t18883),(3,t18884),(5,t18885),(6,t18886),(7,t18887),(9,t18888)])
theorem t8791_ok : checkTreeNode 12 85 7 [2,1,0,0,6,0,0,0,4,0,5] [] [] t8791 = true := by
  dsimp only [t8791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18882_ok,t18883_ok,t18884_ok,t18885_ok,t18886_ok,t18887_ok,t18888_ok]
  decide +kernel
def t8790 : CertTree := (.branch false t18875 [(2,t18876),(4,t18877),(5,t18878),(6,t18879),(7,t18880),(9,t18881)])
theorem t8790_ok : checkTreeNode 12 85 7 [2,1,0,6,0,0,0,0,4,0,5] [] [] t8790 = true := by
  dsimp only [t8790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18875_ok,t18876_ok,t18877_ok,t18878_ok,t18879_ok,t18880_ok,t18881_ok]
  decide +kernel
end Pure12L85
