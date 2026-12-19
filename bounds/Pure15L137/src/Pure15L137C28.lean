import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3797 : Forces 15 137 11 [1,3,0,0,0,7,0,5,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a49cc44f34518828c2),(2,p 0x3aeae5a9229482641cc3cd24418820c2),(2,p 0x1d5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step3798 : Forces 15 137 11 [1,3,10,0,0,7,0,5,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step3799 : Forces 15 137 11 [1,3,0,10,0,7,0,5,9,0,0,0,6,2] [] Required := by
  refine priced 49 [(2,p 0x1d75d394918a41528e626414834618830c2),(3,p 0x1d7572d4914a41320e61e314824418820c2),(1,p 0x1d657294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step3800 : Forces 15 137 11 [1,3,0,0,10,7,0,5,9,0,0,0,6,2] [] Required := by
  refine priced 10004 [(348,p 0x1d75d394918a41528e612729134618830c2),(174,p 0x1d75d314916a41524e612728f34618830c2),(348,p 0x1d7592d4916a41324e610728d2c418820c2),(347,p 0x757294a1073891c318818c2),(87,p 0x757294a0e73891c318818c2)] ?_
  decide +kernel

theorem step3801 : Forces 15 137 11 [1,3,0,0,0,7,10,5,9,0,0,0,6,2] [] Required := by
  refine priced 10003 [(14,p 0x1d75d394918a40b51c5a8c4d13c718838c2),(94,p 0x1d75d394918a40a51c528c4d13c718838c2),(89,p 0x1d75d394918a40a51c528c4d134618830c2),(71,p 0x1d75d394918a40a51c528c4cf34618830c2),(108,p 0x1d75d394916a40a51c528c4cf34618830c2),(56,p 0x1d75d354916a40a51c528c3cd34618830c2),(606,p 0x75d5cb52452903cd24418820c2),(56,p 0x3adae5a923491c318818c2),(230,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step3802 : Forces 15 137 11 [1,3,0,0,0,7,0,5,9,10,0,0,6,2] [] Required := by
  refine priced 10006 [(93,p 0x1d74e5a872d231682e51cc4d134618830c2),(463,p 0x1d74e5a872d231682a51cc4cf34618830c2),(185,p 0xeba5ad42d692a49cc3cd24418820c2),(278,p 0x7592d6a2241cc34b24418820c2),(185,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step8607 : Forces 15 137 12 [1,3,0,0,0,7,0,5,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step8608 : Forces 15 137 12 [1,3,11,0,0,7,0,5,9,0,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step8609 : Forces 15 137 12 [1,3,0,11,0,7,0,5,9,0,10,0,6,2] [] Required := by
  refine priced 10002 [(128,p 0xe9cc59d394918a4172ce626414834618830c2),(128,p 0xe9cc59d394918a41528e622394834618830c2),(129,p 0xe9cc59d314916a41524e622394834618830c2),(897,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step8610 : Forces 15 137 12 [1,3,0,0,11,7,0,5,9,0,10,0,6,2] [] Required := by
  refine priced 10004 [(282,p 0xe9cc59d394918a41528e612728f34618830c2),(211,p 0xe9cc5992d4916a41324e610728d2c518828c2),(493,p 0xe9cc5992d4916a41324e610728d2c418820c2),(141,p 0xe9cc5972d4914a41320e60e728d24418820c2),(141,p 0x3a6316294a0e73891c318818c2)] ?_
  decide +kernel

theorem step8611 : Forces 15 137 12 [1,3,0,0,0,7,11,5,9,0,10,0,6,2] [] Required := by
  refine priced 10000 [(145,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(290,p 0x74e62cc96a48b520528e44d24418820c2),(1014,p 0x3a73165cb52452903cd24418820c2)] ?_
  decide +kernel

theorem step8612 : Forces 15 137 12 [1,3,0,0,0,7,0,5,9,11,10,0,6,2] [] Required := by
  refine priced 10001 [(120,p 0xe9cc58e628731239882e59cc5513c618830c2),(299,p 0xe9cc58e628731239882e51cc4cf34618830c2),(120,p 0x74e62c731431892e51cc4cf34618830c2),(419,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step8613 : Forces 15 137 12 [1,3,0,0,0,7,0,5,9,0,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x325a9229482641cc3cd24418820c2)] ?_
  decide +kernel

theorem step3803 : Forces 15 137 11 [1,3,0,0,0,7,0,5,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step8607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8608⟩, step8609⟩, step8610⟩, True.intro⟩, step8611⟩, True.intro⟩, True.intro⟩, step8612⟩, True.intro⟩, step8613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8614 : Forces 15 137 12 [1,3,0,0,0,7,0,5,9,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a49cc44f34518828c2),(2,p 0xeae5a9229482641cc3cd24418820c2),(2,p 0x5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step8615 : Forces 15 137 12 [1,3,11,0,0,7,0,5,9,0,0,10,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step8616 : Forces 15 137 12 [1,3,0,11,0,7,0,5,9,0,0,10,6,2] [] Required := by
  refine priced 10002 [(486,p 0x75d354918a41528e626414834618830c2),(208,p 0x7592d4914a41324e61a314824418820c2),(139,p 0x757294914a41324e61a314824418820c2),(209,p 0x757294914a41320e61a314824418820c2),(69,p 0x6d7294914a41320e61a314824418820c2),(70,p 0x657294914a4111ce61a294824418820c2)] ?_
  decide +kernel

theorem step8617 : Forces 15 137 12 [1,3,0,0,11,7,0,5,9,0,0,10,6,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step8618 : Forces 15 137 12 [1,3,0,0,0,7,11,5,9,0,0,10,6,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step8619 : Forces 15 137 12 [1,3,0,0,0,7,0,5,9,11,0,10,6,2] [] Required := by
  refine priced 10005 [(519,p 0x74e5a872d231682a51cc4d134618830c2),(148,p 0x3a62d42d692641cc34d24418820c2),(74,p 0x3a62d42d692641cc34b24418820c2),(148,p 0x1b2d6a2641cc34b24418820c2),(74,p 0x192d6a2241cc34b24418820c2),(370,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step8620 : Forces 15 137 12 [1,3,0,0,0,7,0,5,9,0,11,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x325a9229482641cc3cd24418820c2)] ?_
  decide +kernel

theorem step3804 : Forces 15 137 11 [1,3,0,0,0,7,0,5,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step8614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8615⟩, step8616⟩, step8617⟩, True.intro⟩, step8618⟩, True.intro⟩, True.intro⟩, step8619⟩, step8620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1937 : Forces 15 137 10 [1,3,0,0,0,7,0,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3798⟩, step3799⟩, step3800⟩, True.intro⟩, step3801⟩, True.intro⟩, True.intro⟩, step3802⟩, step3803⟩, step3804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3805 : Forces 15 137 11 [1,3,0,0,0,7,0,5,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8621 : Forces 15 137 12 [1,3,10,0,0,7,0,5,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step8622 : Forces 15 137 12 [1,3,10,11,0,7,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(336,p 0xeba72d45cb4a0a94731120a40c51862883142),(84,p 0x1d64b5a8a94941320e61a2948),(504,p 0x1d64b5a8a94941120e61a2948),(673,p 0x1d64b5a8a9494111ce61a2948),(420,p 0x1d64b5a8a9294111ce61a2948),(84,p 0x1d5cb5a8a9294111ce61a2948)] ?_
  decide +kernel

theorem step8623 : Forces 15 137 12 [1,3,10,0,11,7,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xeba72d45cb4a0a92730839468c41862083102),(416,p 0xeba72d45cb4a0a92730839468c41852082902),(834,p 0x7572d6a2a4a504473982108)] ?_
  decide +kernel

theorem step8624 : Forces 15 137 12 [1,3,10,0,0,7,11,5,0,9,0,0,6,2] [] Required := by
  refine priced 10006 [(583,p 0xeba72d464b4a0524e29262278c41862083102),(388,p 0x3ac96b51525281a48841842082102),(777,p 0x3ab96b51525281a2108),(97,p 0xeae5ad42529162108)] ?_
  decide +kernel

theorem step8625 : Forces 15 137 12 [1,3,10,0,0,7,0,5,11,9,0,0,6,2] [] Required := by
  refine priced 10002 [(531,p 0xeba72d4396918b41528e62678c41862083102),(49,p 0xeba72d4316916b41528e62678c41862083102),(434,p 0x7592d6a16b49320e61a58841842082102),(290,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step8626 : Forces 15 137 12 [1,3,10,0,0,7,0,5,0,9,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step8627 : Forces 15 137 12 [1,3,10,0,0,7,0,5,0,9,0,11,6,2] [] Required := by
  refine priced 9998 [(588,p 0x74e5a8b96941524e62268c41852082902),(392,p 0x74c5a8a94941120e61a58841842082102),(196,p 0x64b5a8a94941120e61a58841842082102),(1177,p 0x2d6b264a5020e71a2108)] ?_
  decide +kernel

theorem step3806 : Forces 15 137 11 [1,3,10,0,0,7,0,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step8621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8622⟩, step8623⟩, True.intro⟩, step8624⟩, True.intro⟩, step8625⟩, True.intro⟩, step8626⟩, step8627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8628 : Forces 15 137 12 [1,3,0,10,0,7,0,5,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8629 : Forces 15 137 12 [1,3,11,10,0,7,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(336,p 0xeba72d45cb4a0a94731120a40c51862883142),(84,p 0x1d64b5a8a94941320e61a2948),(504,p 0x1d64b5a8a94941120e61a2948),(673,p 0x1d64b5a8a9494111ce61a2948),(420,p 0x1d64b5a8a9294111ce61a2948),(84,p 0x1d5cb5a8a9294111ce61a2948)] ?_
  decide +kernel

theorem step8630 : Forces 15 137 12 [1,3,0,10,11,7,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 10005 [(149,p 0xeba72d46cc4a0b94730a39449c83c618830c2),(299,p 0xeba72d464b4a0a92730839439c834618830c2),(149,p 0xeba72d464b4a0a92730839439c834518828c2),(299,p 0xeba72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step8631 : Forces 15 137 12 [1,3,0,10,0,7,11,5,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(328,p 0xeba72d464b4a0524e292622414834618830c2),(164,p 0xeba72d45cb4a0524e29262239482c418820c2),(328,p 0xeba62d45ca4a0524e252622314824418820c2),(328,p 0x75d316a2a525025271e314824418820c2),(163,p 0x3ac96b51525281a294824418820c2)] ?_
  decide +kernel

theorem step8632 : Forces 15 137 12 [1,3,0,10,0,7,0,5,11,9,0,0,6,2] [] Required := by
  refine priced 9997 [(444,p 0xeba72d4396918b41728e626414834618830c2),(223,p 0x75d316a16b49324e61e314824418820c2),(555,p 0x3ac96b51120e61a314824418820c2)] ?_
  decide +kernel

theorem step8633 : Forces 15 137 12 [1,3,0,10,0,7,0,5,0,9,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e62231482c518828c2)] ?_
  decide +kernel

theorem step17512 : Forces 15 137 13 [1,3,0,10,0,7,0,5,0,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17513 : Forces 15 137 13 [1,3,12,10,0,7,0,5,0,9,0,11,6,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step17514 : Forces 15 137 13 [1,3,0,10,12,7,0,5,0,9,0,11,6,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step17515 : Forces 15 137 13 [1,3,0,10,0,7,12,5,0,9,0,11,6,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step17516 : Forces 15 137 13 [1,3,0,10,0,7,0,5,12,9,0,11,6,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step17517 : Forces 15 137 13 [1,3,0,10,0,7,0,5,0,9,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8634 : Forces 15 137 12 [1,3,0,10,0,7,0,5,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step17512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17513⟩, True.intro⟩, step17514⟩, True.intro⟩, step17515⟩, True.intro⟩, step17516⟩, True.intro⟩, step17517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3807 : Forces 15 137 11 [1,3,0,10,0,7,0,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step8628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8629⟩, True.intro⟩, step8630⟩, True.intro⟩, step8631⟩, True.intro⟩, step8632⟩, True.intro⟩, step8633⟩, step8634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8635 : Forces 15 137 12 [1,3,0,0,10,7,0,5,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8636 : Forces 15 137 12 [1,3,11,0,10,7,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xeba72d45cb4a0a92730839468c41862083102),(416,p 0xeba72d45cb4a0a92730839468c41852082902),(834,p 0x7572d6a2a4a504473982108)] ?_
  decide +kernel

theorem step8637 : Forces 15 137 12 [1,3,0,11,10,7,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 10005 [(149,p 0xeba72d46cc4a0b94730a39449c83c618830c2),(299,p 0xeba72d464b4a0a92730839439c834618830c2),(149,p 0xeba72d464b4a0a92730839439c834518828c2),(299,p 0xeba72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step8638 : Forces 15 137 12 [1,3,0,0,10,7,11,5,0,9,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xeba72d45cb4a0524e252612928f34518828c2),(1,p 0x1d64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step8639 : Forces 15 137 12 [1,3,0,0,10,7,0,5,11,9,0,0,6,2] [] Required := by
  refine priced 9996 [(184,p 0xeba72d439691cb41728e614729134618830c2),(184,p 0xeba72d4396918b41528e614729134618830c2),(61,p 0xeba72d4316916b41528e614729134618830c2),(184,p 0xeba72d4316916b41528e612728f34618830c2),(798,p 0x7572d6a10738b1c318818c2)] ?_
  decide +kernel

theorem step8640 : Forces 15 137 12 [1,3,0,0,10,7,0,5,0,9,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step8641 : Forces 15 137 12 [1,3,0,0,10,7,0,5,0,9,0,11,6,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step3808 : Forces 15 137 11 [1,3,0,0,10,7,0,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step8635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8636⟩, step8637⟩, True.intro⟩, True.intro⟩, step8638⟩, True.intro⟩, step8639⟩, True.intro⟩, step8640⟩, step8641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3809 : Forces 15 137 11 [1,3,0,0,0,7,10,5,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(581,p 0x1d74e5a8b96940a49c524c44f34518828c2),(117,p 0x1d74e5a8b94940a49c524c44f2c418820c2),(116,p 0x1d74e5a8b94940a49c4a4c44d2c418820c2),(233,p 0xeba62d454a4a04a4e3cd24418820c2),(116,p 0x7572d6a2a4a5034924318818c2),(232,p 0x7572d6a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step3810 : Forces 15 137 11 [1,3,0,0,0,7,0,5,10,9,0,0,6,2] [] Required := by
  refine priced 10006 [(93,p 0x1d74e5a872d231682e51cc4d134618830c2),(463,p 0x1d74e5a872d231682a51cc4cf34618830c2),(185,p 0xeba5ad42d692a49cc3cd24418820c2),(278,p 0x7592d6a2241cc34b24418820c2),(185,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step3811 : Forces 15 137 11 [1,3,0,0,0,7,0,5,0,9,10,0,6,2] [] Required := by
  refine priced 10005 [(455,p 0x1d398b1cc5192d282a51cc44f34618830c2),(151,p 0x1d398b1cc5172d282a49cc44d2c418820c2),(303,p 0x1d398b1cc5172d282649cc44d2c418820c2),(152,p 0x1d398b1cc5172d282649cc44d24418820c2)] ?_
  decide +kernel

theorem step8642 : Forces 15 137 12 [1,3,0,0,0,7,0,5,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step17518 : Forces 15 137 13 [1,3,11,0,0,7,0,5,0,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e62278c41852082902),(2,p 0x74b5a8b94941320e61e68841842082102),(2,p 0xb5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step17519 : Forces 15 137 13 [1,3,11,12,0,7,0,5,0,9,0,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step17520 : Forces 15 137 13 [1,3,11,0,12,7,0,5,0,9,0,10,6,2] [] Required := by
  refine priced 16 [(2,p 0x3a62d454a4a0890730739468841842082102),(1,p 0x2d6b264a504473982108),(3,p 0xb5ac992940739c2108)] ?_
  decide +kernel

theorem step17521 : Forces 15 137 13 [1,3,11,0,0,7,12,5,0,9,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step17522 : Forces 15 137 13 [1,3,11,0,0,7,0,5,12,9,0,10,6,2] [] Required := by
  refine priced 10002 [(714,p 0x1d316a16b49120e61a58841842082102),(715,p 0xc96b5111ce61a58841842082102),(1071,p 0x16b5911ce61a2108),(1786,p 0x5ad61ce71a2108)] ?_
  decide +kernel

theorem step17523 : Forces 15 137 13 [1,3,11,0,0,7,0,5,0,9,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e62278c41852082902),(2,p 0xb94941320e61e68841842082102),(2,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step8643 : Forces 15 137 12 [1,3,11,0,0,7,0,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step17518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17519⟩, step17520⟩, True.intro⟩, step17521⟩, True.intro⟩, step17522⟩, True.intro⟩, step17523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17524 : Forces 15 137 13 [1,3,0,11,0,7,0,5,0,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17525 : Forces 15 137 13 [1,3,12,11,0,7,0,5,0,9,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step17526 : Forces 15 137 13 [1,3,0,11,12,7,0,5,0,9,0,10,6,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17527 : Forces 15 137 13 [1,3,0,11,0,7,12,5,0,9,0,10,6,2] [] Required := by
  refine priced 10003 [(526,p 0x3a72d464b4a0524e292622414834518828c2),(76,p 0x3a72d464b4a0524e29262239482c518828c2),(451,p 0x1d316a2a525025271e314824418820c2),(225,p 0x192d6a2a525025271a294824418820c2)] ?_
  decide +kernel

theorem step17528 : Forces 15 137 13 [1,3,0,11,0,7,0,5,12,9,0,10,6,2] [] Required := by
  refine priced 10003 [(167,p 0x3a72d439691cb41728e626414834618830c2),(333,p 0x3a72d4396918b41528e626414834618830c2),(167,p 0xe98b51320e61a314824418820c2),(333,p 0xc96b51320e61a314824418820c2),(167,p 0xc96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step17529 : Forces 15 137 13 [1,3,0,11,0,7,0,5,0,9,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8644 : Forces 15 137 12 [1,3,0,11,0,7,0,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step17524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17525⟩, True.intro⟩, step17526⟩, True.intro⟩, step17527⟩, True.intro⟩, step17528⟩, True.intro⟩, step17529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8645 : Forces 15 137 12 [1,3,0,0,11,7,0,5,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step8646 : Forces 15 137 12 [1,3,0,0,0,7,11,5,0,9,0,10,6,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step8647 : Forces 15 137 12 [1,3,0,0,0,7,0,5,11,9,0,10,6,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step8648 : Forces 15 137 12 [1,3,0,0,0,7,0,5,0,9,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3812 : Forces 15 137 11 [1,3,0,0,0,7,0,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step8642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8643⟩, step8644⟩, step8645⟩, True.intro⟩, step8646⟩, True.intro⟩, step8647⟩, True.intro⟩, step8648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1938 : Forces 15 137 10 [1,3,0,0,0,7,0,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step3805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3806⟩, step3807⟩, step3808⟩, True.intro⟩, step3809⟩, True.intro⟩, step3810⟩, True.intro⟩, step3811⟩, step3812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1939 : Forces 15 137 10 [1,3,0,0,0,7,0,5,0,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x3a73167572d282649cc44d2c518828c2),(1,p 0x3a73166572d282649cc44d2c418820c2)] ?_
  decide +kernel

theorem step3813 : Forces 15 137 11 [1,3,0,0,0,7,0,5,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3814 : Forces 15 137 11 [1,3,10,0,0,7,0,5,0,0,0,9,6,2] [] Required := by
  refine priced 10003 [(385,p 0xebac96941324e62268c41862083102),(384,p 0xeb2a94941120e61e68841842082102),(385,p 0xeb2a94941120e61a58841842082102),(1154,p 0xbaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step3815 : Forces 15 137 11 [1,3,0,10,0,7,0,5,0,0,0,9,6,2] [] Required := by
  refine priced 10003 [(417,p 0xebad98941528e626414834618830c2),(416,p 0xeb2a94941320e61e314824418820c2),(417,p 0xeaea94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step3816 : Forces 15 137 11 [1,3,0,0,10,7,0,5,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step3817 : Forces 15 137 11 [1,3,0,0,0,7,10,5,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step3818 : Forces 15 137 11 [1,3,0,0,0,7,0,5,10,0,0,9,6,2] [] Required := by
  refine collision 7 9 11 13 15 ?_
  decide +kernel

theorem step8649 : Forces 15 137 12 [1,3,0,0,0,7,0,5,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8650 : Forces 15 137 12 [1,3,11,0,0,7,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step17530 : Forces 15 137 13 [1,3,0,11,0,7,0,5,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17531 : Forces 15 137 13 [1,3,12,11,0,7,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17532 : Forces 15 137 13 [1,3,0,11,12,7,0,5,0,10,0,9,6,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17533 : Forces 15 137 13 [1,3,0,11,0,7,12,5,0,10,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step17534 : Forces 15 137 13 [1,3,0,11,0,7,0,5,12,10,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17535 : Forces 15 137 13 [1,3,0,11,0,7,0,5,0,10,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8651 : Forces 15 137 12 [1,3,0,11,0,7,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step17530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17531⟩, True.intro⟩, step17532⟩, True.intro⟩, step17533⟩, True.intro⟩, step17534⟩, True.intro⟩, step17535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17536 : Forces 15 137 13 [1,3,0,0,11,7,0,5,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17537 : Forces 15 137 13 [1,3,12,0,11,7,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17538 : Forces 15 137 13 [1,3,0,12,11,7,0,5,0,10,0,9,6,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17539 : Forces 15 137 13 [1,3,0,0,11,7,12,5,0,10,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step17540 : Forces 15 137 13 [1,3,0,0,11,7,0,5,12,10,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17541 : Forces 15 137 13 [1,3,0,0,11,7,0,5,0,10,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8652 : Forces 15 137 12 [1,3,0,0,11,7,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step17536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17537⟩, step17538⟩, True.intro⟩, True.intro⟩, step17539⟩, True.intro⟩, step17540⟩, True.intro⟩, step17541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8653 : Forces 15 137 12 [1,3,0,0,0,7,11,5,0,10,0,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x74c5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step17542 : Forces 15 137 13 [1,3,0,0,0,7,0,5,11,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step17543 : Forces 15 137 13 [1,3,12,0,0,7,0,5,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17544 : Forces 15 137 13 [1,3,0,12,0,7,0,5,11,10,0,9,6,2] [] Required := by
  refine priced 10003 [(167,p 0x3a72d439691cb41728e626414834618830c2),(333,p 0x3a72d4396918b41528e626414834618830c2),(167,p 0xe98b51320e61a314824418820c2),(333,p 0xc96b51320e61a314824418820c2),(167,p 0xc96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step17545 : Forces 15 137 13 [1,3,0,0,12,7,0,5,11,10,0,9,6,2] [] Required := by
  refine priced 9998 [(294,p 0x3a72d439691cb41728e614729134618830c2),(294,p 0x3a72d4396918b41528e612729134618830c2),(883,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step17546 : Forces 15 137 13 [1,3,0,0,0,7,12,5,11,10,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step17547 : Forces 15 137 13 [1,3,0,0,0,7,0,5,11,10,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step8654 : Forces 15 137 12 [1,3,0,0,0,7,0,5,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step17542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17543⟩, step17544⟩, step17545⟩, True.intro⟩, step17546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8655 : Forces 15 137 12 [1,3,0,0,0,7,0,5,0,10,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3819 : Forces 15 137 11 [1,3,0,0,0,7,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step8649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8650⟩, step8651⟩, step8652⟩, True.intro⟩, step8653⟩, True.intro⟩, step8654⟩, True.intro⟩, step8655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3820 : Forces 15 137 11 [1,3,0,0,0,7,0,5,0,0,10,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x65729282641cc3cd24418820c2)] ?_
  decide +kernel

theorem step1940 : Forces 15 137 10 [1,3,0,0,0,7,0,5,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step3813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3814⟩, step3815⟩, step3816⟩, True.intro⟩, step3817⟩, True.intro⟩, step3818⟩, step3819⟩, step3820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step765 : Forces 15 137 8 [1,3,0,0,0,0,7,5,0,0,0,0,6,2] [] Required := by
  refine priced 10002 [(294,p 0x75d7572d2816939544f2c518828c2),(294,p 0x75d757292814939344f2c518828c2),(147,p 0x75d657292814939344d2c518828c2),(245,p 0x75d655292814939144b24418820c2),(49,p 0x75d5d5292812939144b24418820c2),(246,p 0x75d5d529281293913cb24418820c2),(49,p 0x7595d525281293913cb1c318818c2)] ?_
  decide +kernel

end Pure15L137
