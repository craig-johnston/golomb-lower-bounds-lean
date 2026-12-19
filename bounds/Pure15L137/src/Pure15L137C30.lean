import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1950 : Forces 15 137 10 [1,3,0,0,0,0,0,5,0,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a325a5055344f34518828c2),(2,p 0x75d2d6a2e52504d13cd24418820c2),(2,p 0x1d2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step1951 : Forces 15 137 10 [1,3,9,0,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(851,p 0x3ae9cb5172d282a9a268a41852082902),(426,p 0x3ac96b51529282289a58841842082102),(212,p 0xe96b59525282279a2108)] ?_
  decide +kernel

theorem step1952 : Forces 15 137 10 [1,3,0,9,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10005 [(42,p 0x3ae9cb51d31282aaa6414834618830c2),(84,p 0x3ae9cb5192d282aaa2414834618830c2),(209,p 0x3ae9cb5192d282aaa2394834518828c2),(544,p 0x3ae9cb5172d282a9a231482c518828c2),(251,p 0x3ac96b51529282689a314824418820c2),(293,p 0xc630318c)] ?_
  decide +kernel

theorem step3845 : Forces 15 137 11 [1,3,0,0,9,0,0,5,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a990628f34518828c2),(2,p 0x3ae96b51729282688e628d24418820c2),(2,p 0xe96b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step3846 : Forces 15 137 11 [1,3,10,0,9,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1d74e5a8b9694154c831468c41852082902),(1,p 0x631825291e318c)] ?_
  decide +kernel

theorem step3847 : Forces 15 137 11 [1,3,0,10,9,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8c9694154c8314398834518828c2),(434,p 0x3a5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step8670 : Forces 15 137 12 [1,3,0,0,9,10,0,5,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8671 : Forces 15 137 12 [1,3,11,0,9,10,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xeba72d45cb4a0a92730839468c41862083102),(416,p 0xeba72d45cb4a0a92730839468c41852082902),(834,p 0x7572d6a2a4a504473982108)] ?_
  decide +kernel

theorem step8672 : Forces 15 137 12 [1,3,0,11,9,10,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10005 [(149,p 0xeba72d46cc4a0b94730a39449c83c618830c2),(299,p 0xeba72d464b4a0a92730839439c834618830c2),(149,p 0xeba72d464b4a0a92730839439c834518828c2),(299,p 0xeba72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step8673 : Forces 15 137 12 [1,3,0,0,9,10,11,5,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(175,p 0xeba72d464b4a0524e292612929134618830c2),(702,p 0x75d396a2e5a50292712930f2c518828c2),(527,p 0x1d5cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step8674 : Forces 15 137 12 [1,3,0,0,9,10,0,5,11,7,0,0,6,2] [] Required := by
  refine priced 9996 [(184,p 0xeba72d439691cb41728e614729134618830c2),(184,p 0xeba72d4396918b41528e614729134618830c2),(61,p 0xeba72d4316916b41528e614729134618830c2),(184,p 0xeba72d4316916b41528e612728f34618830c2),(798,p 0x7572d6a10738b1c318818c2)] ?_
  decide +kernel

theorem step8675 : Forces 15 137 12 [1,3,0,0,9,10,0,5,0,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step8676 : Forces 15 137 12 [1,3,0,0,9,10,0,5,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step3848 : Forces 15 137 11 [1,3,0,0,9,10,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step8670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8671⟩, step8672⟩, True.intro⟩, True.intro⟩, step8673⟩, True.intro⟩, step8674⟩, True.intro⟩, step8675⟩, step8676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3849 : Forces 15 137 11 [1,3,0,0,9,0,10,5,0,7,0,0,6,2] [] Required := by
  refine priced 10003 [(513,p 0x1d74e5a8b96940a49c992628f2c518828c2),(513,p 0x1d74e5a8b94940a49c990628d2c518828c2),(256,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step3850 : Forces 15 137 11 [1,3,0,0,9,0,0,5,10,7,0,0,6,2] [] Required := by
  refine priced 10002 [(164,p 0x1d74e5a872d235682ea94629134618830c2),(164,p 0x1d74e5a872d231682aa92629134618830c2),(218,p 0x1d74e5a862d22d682a990628d2c518828c2),(274,p 0x1d74c5a85ad22d682a990628d2c518828c2),(491,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step3851 : Forces 15 137 11 [1,3,0,0,9,0,0,5,0,7,10,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5192d282a990628f34518828c2),(434,p 0x1cc61525282278c62891c318818c2)] ?_
  decide +kernel

theorem step8677 : Forces 15 137 12 [1,3,0,0,9,0,0,5,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step8678 : Forces 15 137 12 [1,3,11,0,9,0,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a8b96941544831468a41852082902),(247,p 0x74c5a8a94941344831468a41852082902),(617,p 0xb5aca9294113c63142108),(494,p 0xb5ac992940f3463142108)] ?_
  decide +kernel

theorem step8679 : Forces 15 137 12 [1,3,0,11,9,0,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 10001 [(233,p 0x74e5a8d989415549314418834618830c2),(232,p 0x74e5a8c9694154c8314398834518828c2),(465,p 0x74e5a8b9494154c831431882c518828c2),(233,p 0x5ad65494a089a318a1c318818c2)] ?_
  decide +kernel

theorem step17549 : Forces 15 137 13 [1,3,0,0,9,11,0,5,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17550 : Forces 15 137 13 [1,3,12,0,9,11,0,5,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step17551 : Forces 15 137 13 [1,3,0,12,9,11,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17552 : Forces 15 137 13 [1,3,0,0,9,11,12,5,0,7,0,10,6,2] [] Required := by
  refine priced 9999 [(952,p 0x1d396a2e5a50292712930f2c518828c2),(477,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step17553 : Forces 15 137 13 [1,3,0,0,9,11,0,5,12,7,0,10,6,2] [] Required := by
  refine priced 9998 [(294,p 0x3a72d439691cb41728e614729134618830c2),(294,p 0x3a72d4396918b41528e612729134618830c2),(883,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step17554 : Forces 15 137 13 [1,3,0,0,9,11,0,5,0,7,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8680 : Forces 15 137 12 [1,3,0,0,9,11,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step17549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17550⟩, step17551⟩, True.intro⟩, True.intro⟩, step17552⟩, True.intro⟩, step17553⟩, True.intro⟩, step17554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8681 : Forces 15 137 12 [1,3,0,0,9,0,11,5,0,7,0,10,6,2] [] Required := by
  refine collision 6 8 11 13 16 ?_
  decide +kernel

theorem step8682 : Forces 15 137 12 [1,3,0,0,9,0,0,5,11,7,0,10,6,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step8683 : Forces 15 137 12 [1,3,0,0,9,0,0,5,0,7,11,10,6,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step3852 : Forces 15 137 11 [1,3,0,0,9,0,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step8677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8678⟩, step8679⟩, True.intro⟩, step8680⟩, step8681⟩, True.intro⟩, step8682⟩, True.intro⟩, step8683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1953 : Forces 15 137 10 [1,3,0,0,9,0,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step3845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3846⟩, step3847⟩, True.intro⟩, step3848⟩, step3849⟩, True.intro⟩, step3850⟩, True.intro⟩, step3851⟩, step3852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3853 : Forces 15 137 11 [1,3,0,0,0,9,0,5,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3854 : Forces 15 137 11 [1,3,10,0,0,9,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10002 [(811,p 0x1d74e5a8b96941524e62268c41852082902),(270,p 0x1d64b5a8a94941120e61a58841842082102),(541,p 0x1d5cb5a8a9294111ce61a2108)] ?_
  decide +kernel

theorem step3855 : Forces 15 137 11 [1,3,0,10,0,9,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 164 [(1,p 0x1d74e5a8d98941528e622414834618830c2),(1,p 0x1d74e5a8c96941528e622414834618830c2),(8,p 0x1d74e5a8c96941528e622394834518828c2),(4,p 0x1d74e5a8b96941524e62231482c518828c2),(4,p 0x1d64b5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step8684 : Forces 15 137 12 [1,3,0,0,10,9,0,5,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8685 : Forces 15 137 12 [1,3,11,0,10,9,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xeba72d45cb4a0a92730839468c41862083102),(416,p 0xeba72d45cb4a0a92730839468c41852082902),(834,p 0x7572d6a2a4a504473982108)] ?_
  decide +kernel

theorem step8686 : Forces 15 137 12 [1,3,0,11,10,9,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10005 [(149,p 0xeba72d46cc4a0b94730a39449c83c618830c2),(299,p 0xeba72d464b4a0a92730839439c834618830c2),(149,p 0xeba72d464b4a0a92730839439c834518828c2),(299,p 0xeba72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step8687 : Forces 15 137 12 [1,3,0,0,10,9,11,5,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(175,p 0xeba72d464b4a0524e292612929134618830c2),(702,p 0x75d396a2e5a50292712930f2c518828c2),(527,p 0x1d5cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step8688 : Forces 15 137 12 [1,3,0,0,10,9,0,5,11,7,0,0,6,2] [] Required := by
  refine priced 9996 [(184,p 0xeba72d439691cb41728e614729134618830c2),(184,p 0xeba72d4396918b41528e614729134618830c2),(61,p 0xeba72d4316916b41528e614729134618830c2),(184,p 0xeba72d4316916b41528e612728f34618830c2),(798,p 0x7572d6a10738b1c318818c2)] ?_
  decide +kernel

theorem step8689 : Forces 15 137 12 [1,3,0,0,10,9,0,5,0,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step8690 : Forces 15 137 12 [1,3,0,0,10,9,0,5,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step3856 : Forces 15 137 11 [1,3,0,0,10,9,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step8684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8685⟩, step8686⟩, True.intro⟩, True.intro⟩, step8687⟩, True.intro⟩, step8688⟩, True.intro⟩, step8689⟩, step8690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3857 : Forces 15 137 11 [1,3,0,0,0,9,10,5,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(581,p 0x1d74e5a8b96940a49c524c44f34518828c2),(117,p 0x1d74e5a8b94940a49c524c44f2c418820c2),(116,p 0x1d74e5a8b94940a49c4a4c44d2c418820c2),(233,p 0xeba62d454a4a04a4e3cd24418820c2),(116,p 0x7572d6a2a4a5034924318818c2),(232,p 0x7572d6a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step3858 : Forces 15 137 11 [1,3,0,0,0,9,0,5,10,7,0,0,6,2] [] Required := by
  refine priced 10006 [(93,p 0x1d74e5a872d231682e51cc4d134618830c2),(463,p 0x1d74e5a872d231682a51cc4cf34618830c2),(185,p 0xeba5ad42d692a49cc3cd24418820c2),(278,p 0x7592d6a2241cc34b24418820c2),(185,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step3859 : Forces 15 137 11 [1,3,0,0,0,9,0,5,0,7,10,0,6,2] [] Required := by
  refine priced 10005 [(455,p 0x1d398b1cc5192d282a51cc44f34618830c2),(151,p 0x1d398b1cc5172d282a49cc44d2c418820c2),(303,p 0x1d398b1cc5172d282649cc44d2c418820c2),(152,p 0x1d398b1cc5172d282649cc44d24418820c2)] ?_
  decide +kernel

theorem step8691 : Forces 15 137 12 [1,3,0,0,0,9,0,5,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8692 : Forces 15 137 12 [1,3,11,0,0,9,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 10000 [(286,p 0x74e5a8b96941524e62268c41852082902),(571,p 0x74e5a8b96941524e62268a41852082902),(286,p 0x64b5a8a94941120e61a58841842082102),(571,p 0x2d6b264a5020e71a2108)] ?_
  decide +kernel

theorem step17555 : Forces 15 137 13 [1,3,0,11,0,9,0,5,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17556 : Forces 15 137 13 [1,3,12,11,0,9,0,5,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step17557 : Forces 15 137 13 [1,3,0,11,12,9,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17558 : Forces 15 137 13 [1,3,0,11,0,9,12,5,0,7,0,10,6,2] [] Required := by
  refine priced 10003 [(526,p 0x3a72d464b4a0524e292622414834518828c2),(76,p 0x3a72d464b4a0524e29262239482c518828c2),(451,p 0x1d316a2a525025271e314824418820c2),(225,p 0x192d6a2a525025271a294824418820c2)] ?_
  decide +kernel

theorem step17559 : Forces 15 137 13 [1,3,0,11,0,9,0,5,12,7,0,10,6,2] [] Required := by
  refine priced 10003 [(167,p 0x3a72d439691cb41728e626414834618830c2),(333,p 0x3a72d4396918b41528e626414834618830c2),(167,p 0xe98b51320e61a314824418820c2),(333,p 0xc96b51320e61a314824418820c2),(167,p 0xc96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step17560 : Forces 15 137 13 [1,3,0,11,0,9,0,5,0,7,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8693 : Forces 15 137 12 [1,3,0,11,0,9,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step17555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17556⟩, True.intro⟩, step17557⟩, True.intro⟩, step17558⟩, True.intro⟩, step17559⟩, True.intro⟩, step17560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17561 : Forces 15 137 13 [1,3,0,0,11,9,0,5,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17562 : Forces 15 137 13 [1,3,12,0,11,9,0,5,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step17563 : Forces 15 137 13 [1,3,0,12,11,9,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step28702 : Forces 15 137 14 [1,3,0,0,11,9,12,5,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step28703 : Forces 15 137 14 [1,3,13,0,11,9,12,5,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28704 : Forces 15 137 14 [1,3,0,13,11,9,12,5,0,7,0,10,6,2] [] Required := by
  refine priced 5001 [(326,p 0x74e5a8c96940a49c524c34518828c2),(109,p 0x74e5a8b94940a49c524c34518828c2),(217,p 0x5cb5a852521c318818c2)] ?_
  decide +kernel

theorem step28705 : Forces 15 137 14 [1,3,0,0,11,9,12,5,13,7,0,10,6,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step28706 : Forces 15 137 14 [1,3,0,0,11,9,12,5,0,7,13,10,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step17564 : Forces 15 137 13 [1,3,0,0,11,9,12,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step28702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28703⟩, step28704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28705⟩, True.intro⟩, step28706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17565 : Forces 15 137 13 [1,3,0,0,11,9,0,5,12,7,0,10,6,2] [] Required := by
  refine priced 9998 [(294,p 0x3a72d439691cb41728e614729134618830c2),(294,p 0x3a72d4396918b41528e612729134618830c2),(883,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step17566 : Forces 15 137 13 [1,3,0,0,11,9,0,5,0,7,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8694 : Forces 15 137 12 [1,3,0,0,11,9,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step17561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17562⟩, step17563⟩, True.intro⟩, True.intro⟩, step17564⟩, True.intro⟩, step17565⟩, True.intro⟩, step17566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8695 : Forces 15 137 12 [1,3,0,0,0,9,11,5,0,7,0,10,6,2] [] Required := by
  refine collision 6 8 11 13 16 ?_
  decide +kernel

theorem step8696 : Forces 15 137 12 [1,3,0,0,0,9,0,5,11,7,0,10,6,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step8697 : Forces 15 137 12 [1,3,0,0,0,9,0,5,0,7,11,10,6,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step3860 : Forces 15 137 11 [1,3,0,0,0,9,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step8691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8692⟩, step8693⟩, step8694⟩, True.intro⟩, step8695⟩, True.intro⟩, step8696⟩, True.intro⟩, step8697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1954 : Forces 15 137 10 [1,3,0,0,0,9,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step3853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3854⟩, step3855⟩, step3856⟩, True.intro⟩, step3857⟩, True.intro⟩, step3858⟩, True.intro⟩, step3859⟩, step3860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1955 : Forces 15 137 10 [1,3,0,0,0,0,9,5,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(714,p 0x3ae9cb5172d2814939344f2c518828c2),(357,p 0x3ae98b517292814939344d2c418820c2),(358,p 0x74b5ac992940f2c91c318818c2)] ?_
  decide +kernel

theorem step1956 : Forces 15 137 10 [1,3,0,0,0,0,0,5,9,7,0,0,6,2] [] Required := by
  refine priced 5002 [(230,p 0x3ae9cb50e5a46ad05d54d134618830c2),(115,p 0x3ae98b50b5a45ad055334d2c518828c2),(115,p 0xeae5ad44cf34b24418820c2),(172,p 0x3a5ad644f3491c318818c2)] ?_
  decide +kernel

theorem step1957 : Forces 15 137 10 [1,3,0,0,0,0,0,5,0,7,9,0,6,2] [] Required := by
  refine priced 10002 [(27,p 0x3a7316398a325a505d544f34518828c2),(782,p 0x3a7316398a325a5055344f34518828c2),(27,p 0x3a7316398a325a5055344d2c518828c2),(119,p 0x3a7316398a2e5a505513cb24418820c2),(66,p 0x398c2e4a5044f3491c318818c2),(53,p 0x398c2a4a5044f3491c318818c2),(67,p 0xd630525244f2c91c318818c2),(13,p 0xc6304a5244f2c91c318818c2),(66,p 0xc6304a523cf2c91c318818c2),(53,p 0x1e318c1c318818c2)] ?_
  decide +kernel

theorem step3861 : Forces 15 137 11 [1,3,0,0,0,0,0,5,0,7,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a325a5055344f34518828c2),(2,p 0x1d2d6a2e52504d13cd24418820c2),(2,p 0x2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step3862 : Forces 15 137 11 [1,3,10,0,0,0,0,5,0,7,0,9,6,2] [] Required := by
  refine priced 10000 [(930,p 0xe9cb51729282a9a268a41852082902),(233,p 0xc96b51529282289a58841842082102),(232,p 0xc96b51529282269a2108),(233,p 0x16b59525281e69a2108)] ?_
  decide +kernel

theorem step8698 : Forces 15 137 12 [1,3,0,10,0,0,0,5,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step8699 : Forces 15 137 12 [1,3,11,10,0,0,0,5,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step8700 : Forces 15 137 12 [1,3,0,10,11,0,0,5,0,7,0,9,6,2] [] Required := by
  refine priced 10004 [(138,p 0x74e5a8c969415548314418834618830c2),(483,p 0x74e5a8c9694154c8314398834518828c2),(276,p 0x74e5a8b9694154c831439882c518828c2),(69,p 0x64b5a8a949413446314318824418820c2),(206,p 0x5ad654a4a089a318a1c318818c2)] ?_
  decide +kernel

theorem step17567 : Forces 15 137 13 [1,3,0,10,0,11,0,5,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17568 : Forces 15 137 13 [1,3,12,10,0,11,0,5,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17569 : Forces 15 137 13 [1,3,0,10,12,11,0,5,0,7,0,9,6,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17570 : Forces 15 137 13 [1,3,0,10,0,11,12,5,0,7,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step17571 : Forces 15 137 13 [1,3,0,10,0,11,0,5,12,7,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17572 : Forces 15 137 13 [1,3,0,10,0,11,0,5,0,7,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8701 : Forces 15 137 12 [1,3,0,10,0,11,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step17567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17568⟩, True.intro⟩, step17569⟩, True.intro⟩, step17570⟩, True.intro⟩, step17571⟩, True.intro⟩, step17572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8702 : Forces 15 137 12 [1,3,0,10,0,0,11,5,0,7,0,9,6,2] [] Required := by
  refine priced 10000 [(390,p 0x74e5a8c96940a49caa239482c518828c2),(519,p 0x74e5a8b94940a49c9a239482c518828c2),(43,p 0x74c5a8a94940a49c89a294824418820c2),(260,p 0x64b5a8a94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step8703 : Forces 15 137 12 [1,3,0,10,0,0,0,5,11,7,0,9,6,2] [] Required := by
  refine priced 10001 [(333,p 0x74e5a872d235682aaa6414834618830c2),(334,p 0x74e5a862d22d682a9a231482c518828c2),(333,p 0x192d6a2689a294824418820c2),(333,p 0x2d6b2279a29481c318818c2)] ?_
  decide +kernel

theorem step8704 : Forces 15 137 12 [1,3,0,10,0,0,0,5,0,7,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step3863 : Forces 15 137 11 [1,3,0,10,0,0,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step8698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8699⟩, True.intro⟩, step8700⟩, step8701⟩, step8702⟩, True.intro⟩, step8703⟩, True.intro⟩, step8704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8705 : Forces 15 137 12 [1,3,0,0,10,0,0,5,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step8706 : Forces 15 137 12 [1,3,11,0,10,0,0,5,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step8707 : Forces 15 137 12 [1,3,0,11,10,0,0,5,0,7,0,9,6,2] [] Required := by
  refine priced 10004 [(138,p 0x74e5a8c969415548314418834618830c2),(483,p 0x74e5a8c9694154c8314398834518828c2),(276,p 0x74e5a8b9694154c831439882c518828c2),(69,p 0x64b5a8a949413446314318824418820c2),(206,p 0x5ad654a4a089a318a1c318818c2)] ?_
  decide +kernel

theorem step17573 : Forces 15 137 13 [1,3,0,0,10,11,0,5,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17574 : Forces 15 137 13 [1,3,12,0,10,11,0,5,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17575 : Forces 15 137 13 [1,3,0,12,10,11,0,5,0,7,0,9,6,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17576 : Forces 15 137 13 [1,3,0,0,10,11,12,5,0,7,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step17577 : Forces 15 137 13 [1,3,0,0,10,11,0,5,12,7,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17578 : Forces 15 137 13 [1,3,0,0,10,11,0,5,0,7,12,9,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step8708 : Forces 15 137 12 [1,3,0,0,10,11,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step17573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17574⟩, step17575⟩, True.intro⟩, True.intro⟩, step17576⟩, True.intro⟩, step17577⟩, True.intro⟩, step17578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8709 : Forces 15 137 12 [1,3,0,0,10,0,11,5,0,7,0,9,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8b96940a49c990628f2c518828c2),(477,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step8710 : Forces 15 137 12 [1,3,0,0,10,0,0,5,11,7,0,9,6,2] [] Required := by
  refine priced 9999 [(238,p 0x74e5a872d239682ea94629334618830c2),(79,p 0x74e5a872d239682ea92629134618830c2),(318,p 0x74e5a862d22d682a990628d2c518828c2),(1111,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step8711 : Forces 15 137 12 [1,3,0,0,10,0,0,5,0,7,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step3864 : Forces 15 137 11 [1,3,0,0,10,0,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step8705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8706⟩, step8707⟩, True.intro⟩, step8708⟩, step8709⟩, True.intro⟩, step8710⟩, True.intro⟩, step8711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8712 : Forces 15 137 12 [1,3,0,0,0,10,0,5,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8713 : Forces 15 137 12 [1,3,11,0,0,10,0,5,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step17579 : Forces 15 137 13 [1,3,0,11,0,10,0,5,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17580 : Forces 15 137 13 [1,3,12,11,0,10,0,5,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17581 : Forces 15 137 13 [1,3,0,11,12,10,0,5,0,7,0,9,6,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17582 : Forces 15 137 13 [1,3,0,11,0,10,12,5,0,7,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step17583 : Forces 15 137 13 [1,3,0,11,0,10,0,5,12,7,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17584 : Forces 15 137 13 [1,3,0,11,0,10,0,5,0,7,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8714 : Forces 15 137 12 [1,3,0,11,0,10,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step17579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17580⟩, True.intro⟩, step17581⟩, True.intro⟩, step17582⟩, True.intro⟩, step17583⟩, True.intro⟩, step17584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17585 : Forces 15 137 13 [1,3,0,0,11,10,0,5,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17586 : Forces 15 137 13 [1,3,12,0,11,10,0,5,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17587 : Forces 15 137 13 [1,3,0,12,11,10,0,5,0,7,0,9,6,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17588 : Forces 15 137 13 [1,3,0,0,11,10,12,5,0,7,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step17589 : Forces 15 137 13 [1,3,0,0,11,10,0,5,12,7,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17590 : Forces 15 137 13 [1,3,0,0,11,10,0,5,0,7,12,9,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step8715 : Forces 15 137 12 [1,3,0,0,11,10,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step17585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17586⟩, step17587⟩, True.intro⟩, True.intro⟩, step17588⟩, True.intro⟩, step17589⟩, True.intro⟩, step17590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8716 : Forces 15 137 12 [1,3,0,0,0,10,11,5,0,7,0,9,6,2] [] Required := by
  refine priced 9999 [(459,p 0x74e5a8b96940a49c524c44f2c518828c2),(458,p 0x74e5a8b94940a49c4a4c44d2c518828c2),(92,p 0x74e5a8b94940a49c4a4c44d2c418820c2),(92,p 0x325ad454a4a04a4e34b24418820c2),(183,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step8717 : Forces 15 137 12 [1,3,0,0,0,10,0,5,11,7,0,9,6,2] [] Required := by
  refine priced 10002 [(513,p 0x74e5a872d239682e51cc4d134618830c2),(256,p 0x172d6a2239cc34b24418820c2),(513,p 0x2d6b2239cc3491c318818c2),(256,p 0xb5ac41ce3491c318818c2)] ?_
  decide +kernel

theorem step8718 : Forces 15 137 12 [1,3,0,0,0,10,0,5,0,7,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3865 : Forces 15 137 11 [1,3,0,0,0,10,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step8712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8713⟩, step8714⟩, step8715⟩, True.intro⟩, step8716⟩, True.intro⟩, step8717⟩, True.intro⟩, step8718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3866 : Forces 15 137 11 [1,3,0,0,0,0,10,5,0,7,0,9,6,2] [] Required := by
  refine collision 6 8 11 13 15 ?_
  decide +kernel

theorem step3867 : Forces 15 137 11 [1,3,0,0,0,0,0,5,10,7,0,9,6,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step3868 : Forces 15 137 11 [1,3,0,0,0,0,0,5,0,7,10,9,6,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step1958 : Forces 15 137 10 [1,3,0,0,0,0,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step3861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3862⟩, step3863⟩, step3864⟩, step3865⟩, step3866⟩, True.intro⟩, step3867⟩, True.intro⟩, step3868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1287 : Forces 15 137 9 [1,3,0,0,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step1950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1951⟩, step1952⟩, step1953⟩, step1954⟩, step1955⟩, True.intro⟩, step1956⟩, True.intro⟩, step1957⟩, step1958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step767 : Forces 15 137 8 [1,3,0,0,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine advance 12 14 ?_ step1287
  decide +kernel

theorem step768 : Forces 15 137 8 [1,3,0,0,0,0,0,5,0,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ceae5a504d344d2c518828c2),(1,p 0x74e62ccae5a504d344d2c418820c2)] ?_
  decide +kernel

theorem step1959 : Forces 15 137 10 [1,3,0,0,0,0,0,5,0,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0x3aeb25a5055344f34518828c2),(2,p 0x3abae52504d13cd24418820c2),(2,p 0x2eaaa4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step1960 : Forces 15 137 10 [1,3,9,0,0,0,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 13 13 ?_
  decide +kernel

end Pure15L137
