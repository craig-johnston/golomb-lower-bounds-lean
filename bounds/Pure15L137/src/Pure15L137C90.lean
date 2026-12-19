import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4770 : Forces 15 137 11 [1,3,0,0,6,0,0,9,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a990628f34518828c2),(2,p 0x3ae96b51729282688e628d24418820c2),(2,p 0xe96b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step10575 : Forces 15 137 12 [1,3,10,0,6,0,0,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c9694154c831478c41852082902),(2,p 0x1d74b5a8b94941344731468841842082102),(2,p 0x74b5aca9294113c63142108)] ?_
  decide +kernel

theorem step10576 : Forces 15 137 12 [1,3,10,11,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a99062873103186),(2,p 0x1d74b5a8b9494134473143188),(2,p 0x3a5ad65494a089e318a)] ?_
  decide +kernel

theorem step10577 : Forces 15 137 12 [1,3,10,0,6,11,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xeba72d464b4a0a92730939478c41862083102),(769,p 0xd96b5894a439ce),(770,p 0xc96b5894a439ce)] ?_
  decide +kernel

theorem step19984 : Forces 15 137 13 [1,3,10,0,6,0,11,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step19985 : Forces 15 137 13 [1,3,10,12,6,0,11,9,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c99062873103186),(2,p 0xeba5ad45ca4a04a4e4473143188),(2,p 0xe96b59525281e318a)] ?_
  decide +kernel

theorem step19986 : Forces 15 137 13 [1,3,10,0,6,12,11,9,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae9cb5172d2814938949878c41852082902),(834,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step19987 : Forces 15 137 13 [1,3,10,0,6,0,11,9,12,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step19988 : Forces 15 137 13 [1,3,10,0,6,0,11,9,0,8,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step19989 : Forces 15 137 13 [1,3,10,0,6,0,11,9,0,8,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step10578 : Forces 15 137 12 [1,3,10,0,6,0,11,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19985⟩, True.intro⟩, step19986⟩, True.intro⟩, True.intro⟩, step19987⟩, True.intro⟩, step19988⟩, step19989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10579 : Forces 15 137 12 [1,3,10,0,6,0,0,9,11,8,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0xeba72d42d6916b4154c831468c41852082902),(477,p 0xe96b5913463142108),(476,p 0x1e318c)] ?_
  decide +kernel

theorem step10580 : Forces 15 137 12 [1,3,10,0,6,0,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b9694154c831468a41852082902)] ?_
  decide +kernel

theorem step10581 : Forces 15 137 12 [1,3,10,0,6,0,0,9,0,8,0,11,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94941544831468a41852082902),(1,p 0xb5aca9294113463142908),(1,p 0x5ad625291e318c)] ?_
  decide +kernel

theorem step4771 : Forces 15 137 11 [1,3,10,0,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step10575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10576⟩, True.intro⟩, step10577⟩, step10578⟩, True.intro⟩, step10579⟩, True.intro⟩, step10580⟩, step10581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4772 : Forces 15 137 11 [1,3,0,10,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(69,p 0x1d74e5a8c9694154c8314418834618830c2),(105,p 0x1d74e5a8c9694154c8314418834518828c2),(555,p 0x1d74e5a8c9694154c8314398834518828c2),(70,p 0x1d74e5a8b9694154c8314398834518828c2),(173,p 0x1d74c5a8b9494154c831439882c518828c2),(35,p 0x1d5cb5a8a9494113c631431882c518828c2)] ?_
  decide +kernel

theorem step10582 : Forces 15 137 12 [1,3,0,0,6,10,0,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10583 : Forces 15 137 12 [1,3,11,0,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xeba72d464b4a0a92730939478c41862083102),(769,p 0xd96b5894a439ce),(770,p 0xc96b5894a439ce)] ?_
  decide +kernel

theorem step10584 : Forces 15 137 12 [1,3,0,11,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xeba72d464b4a0a92730839441c834618830c2),(476,p 0xeba72d464b4a0a92730839439c834518828c2),(238,p 0xeba72d45ca4a0a92730839439c834518828c2),(715,p 0xc6304a52)] ?_
  decide +kernel

theorem step19990 : Forces 15 137 13 [1,3,0,0,6,10,11,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a325a50292712930f34518828c2),(2,p 0x3ae96b517292812938d24418820c2),(2,p 0x74b5aca9294091c318818c2)] ?_
  decide +kernel

theorem step19991 : Forces 15 137 13 [1,3,12,0,6,10,11,9,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step19992 : Forces 15 137 13 [1,3,0,12,6,10,11,9,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c34518828c2),(2,p 0xeba5ad45ca4a04a4e24418820c2),(2,p 0x1d2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step19993 : Forces 15 137 13 [1,3,0,0,6,10,11,9,12,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step19994 : Forces 15 137 13 [1,3,0,0,6,10,11,9,0,8,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step30058 : Forces 15 137 14 [1,3,0,0,6,10,11,9,0,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step30059 : Forces 15 137 14 [1,3,13,0,6,10,11,9,0,8,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30060 : Forces 15 137 14 [1,3,0,13,6,10,11,9,0,8,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step30061 : Forces 15 137 14 [1,3,0,0,6,10,11,9,13,8,0,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step30062 : Forces 15 137 14 [1,3,0,0,6,10,11,9,0,8,13,12,5,2] [] Required := by
  refine collision 5 8 10 13 30 ?_
  decide +kernel

theorem step19995 : Forces 15 137 13 [1,3,0,0,6,10,11,9,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step30058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30059⟩, step30060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30061⟩, True.intro⟩, step30062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10585 : Forces 15 137 12 [1,3,0,0,6,10,11,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19991⟩, step19992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19993⟩, True.intro⟩, step19994⟩, step19995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10586 : Forces 15 137 12 [1,3,0,0,6,10,0,9,11,8,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step10587 : Forces 15 137 12 [1,3,0,0,6,10,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step10588 : Forces 15 137 12 [1,3,0,0,6,10,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step4773 : Forces 15 137 11 [1,3,0,0,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step10582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10583⟩, step10584⟩, True.intro⟩, True.intro⟩, step10585⟩, True.intro⟩, step10586⟩, True.intro⟩, step10587⟩, step10588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10589 : Forces 15 137 12 [1,3,0,0,6,0,10,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c990628f34518828c2),(2,p 0x1d74b5a8b94940949c88e628d24418820c2),(2,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step19996 : Forces 15 137 13 [1,3,11,0,6,0,10,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step19997 : Forces 15 137 13 [1,3,11,12,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c99062873103186),(2,p 0xeba5ad45ca4a04a4e4473143188),(2,p 0xe96b59525281e318a)] ?_
  decide +kernel

theorem step19998 : Forces 15 137 13 [1,3,11,0,6,12,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae9cb5172d2814938949878c41852082902),(834,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step19999 : Forces 15 137 13 [1,3,11,0,6,0,10,9,12,8,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x3ae9ab50b5a45ad04c831468a41852082902),(1,p 0xeae5ad43c63142908)] ?_
  decide +kernel

theorem step20000 : Forces 15 137 13 [1,3,11,0,6,0,10,9,0,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step20001 : Forces 15 137 13 [1,3,11,0,6,0,10,9,0,8,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10590 : Forces 15 137 12 [1,3,11,0,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19997⟩, True.intro⟩, step19998⟩, True.intro⟩, True.intro⟩, step19999⟩, True.intro⟩, step20000⟩, step20001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10591 : Forces 15 137 12 [1,3,0,11,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xeba72d464b4a0524e4c8314398834518828c2),(434,p 0xe96b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step10592 : Forces 15 137 12 [1,3,0,0,6,11,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x75d396a2e5a50292712930f2c518828c2),(834,p 0x1d5cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step10593 : Forces 15 137 12 [1,3,0,0,6,0,10,9,11,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step10594 : Forces 15 137 12 [1,3,0,0,6,0,10,9,0,8,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step20002 : Forces 15 137 13 [1,3,0,0,6,0,10,9,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step20003 : Forces 15 137 13 [1,3,12,0,6,0,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20004 : Forces 15 137 13 [1,3,0,12,6,0,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step20005 : Forces 15 137 13 [1,3,0,0,6,12,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step20006 : Forces 15 137 13 [1,3,0,0,6,0,10,9,12,8,0,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step20007 : Forces 15 137 13 [1,3,0,0,6,0,10,9,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step10595 : Forces 15 137 12 [1,3,0,0,6,0,10,9,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step20002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20003⟩, step20004⟩, True.intro⟩, step20005⟩, True.intro⟩, True.intro⟩, step20006⟩, True.intro⟩, step20007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4774 : Forces 15 137 11 [1,3,0,0,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step10589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10590⟩, step10591⟩, True.intro⟩, step10592⟩, True.intro⟩, True.intro⟩, step10593⟩, True.intro⟩, step10594⟩, step10595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10596 : Forces 15 137 12 [1,3,0,0,6,0,0,9,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a990628f34518828c2),(2,p 0xeba5ad42d692688e628d24418820c2),(2,p 0x1d2d6b2278c62891c318818c2)] ?_
  decide +kernel

theorem step10597 : Forces 15 137 12 [1,3,11,0,6,0,0,9,10,8,0,0,5,2] [] Required := by
  refine priced 10001 [(152,p 0xeba72d4356916b41554931478c41862083102),(151,p 0xeba72d4316916b41554931478c41862083102),(606,p 0xeba72d42d6916b4154c831468a41852082902),(152,p 0xe96b5913463142908),(303,p 0xe96b5913463142108)] ?_
  decide +kernel

theorem step10598 : Forces 15 137 12 [1,3,0,11,6,0,0,9,10,8,0,0,5,2] [] Required := by
  refine priced 9999 [(46,p 0xeba72d4316916b415549314418834618830c2),(780,p 0xeba72d4316916b4154c8314398834518828c2),(91,p 0x75d316a16b4954c831439882c518828c2),(138,p 0x3ab96b513446314318824418820c2)] ?_
  decide +kernel

theorem step10599 : Forces 15 137 12 [1,3,0,0,6,11,0,9,10,8,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step10600 : Forces 15 137 12 [1,3,0,0,6,0,11,9,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(278,p 0xeba72d4396918b40b59ca94629134618830c2),(416,p 0x75d396a16b48b5a0990628d2c518828c2),(139,p 0x3ae98b50b5a4890628d2c518828c2),(139,p 0x1d5cb5a878c628b1c318818c2),(417,p 0x74b5ac68c628b1c318818c2)] ?_
  decide +kernel

theorem step10601 : Forces 15 137 12 [1,3,0,0,6,0,0,9,10,8,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step10602 : Forces 15 137 12 [1,3,0,0,6,0,0,9,10,8,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step4775 : Forces 15 137 11 [1,3,0,0,6,0,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step10596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10597⟩, step10598⟩, True.intro⟩, step10599⟩, step10600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step10601⟩, step10602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4776 : Forces 15 137 11 [1,3,0,0,6,0,0,9,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a990628d2c518828c2)] ?_
  decide +kernel

theorem step10603 : Forces 15 137 12 [1,3,0,0,6,0,0,9,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step10604 : Forces 15 137 12 [1,3,11,0,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step10605 : Forces 15 137 12 [1,3,0,11,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step10606 : Forces 15 137 12 [1,3,0,0,6,11,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step20008 : Forces 15 137 13 [1,3,0,0,6,0,11,9,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step20009 : Forces 15 137 13 [1,3,12,0,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step20010 : Forces 15 137 13 [1,3,0,12,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3a72d464b4a0524e4c8314398834518828c2),(434,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step30063 : Forces 15 137 14 [1,3,0,0,6,12,11,9,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step30064 : Forces 15 137 14 [1,3,13,0,6,12,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30065 : Forces 15 137 14 [1,3,0,13,6,12,11,9,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(225,p 0xe9cb51d312814938a4984a4a34618830c2),(674,p 0x74e5a8b96940a49c4a4c34518828c2),(112,p 0x2d6b2a525024318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step30066 : Forces 15 137 14 [1,3,0,0,6,12,11,9,13,8,0,10,5,2] [] Required := by
  refine priced 33 [(2,p 0x74e5a872d2316816b39134618830c2),(2,p 0x16b58b1c318818c2),(1,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step30067 : Forces 15 137 14 [1,3,0,0,6,12,11,9,0,8,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step20011 : Forces 15 137 13 [1,3,0,0,6,12,11,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step30063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30064⟩, step30065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30066⟩, True.intro⟩, step30067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20012 : Forces 15 137 13 [1,3,0,0,6,0,11,9,12,8,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step20013 : Forces 15 137 13 [1,3,0,0,6,0,11,9,0,8,12,10,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step10607 : Forces 15 137 12 [1,3,0,0,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step20008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20009⟩, step20010⟩, True.intro⟩, step20011⟩, True.intro⟩, True.intro⟩, step20012⟩, True.intro⟩, step20013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10608 : Forces 15 137 12 [1,3,0,0,6,0,0,9,11,8,0,10,5,2] [] Required := by
  refine priced 10004 [(145,p 0x74e5a872d235682ea94629134618830c2),(145,p 0x74e5a872d231682aa92629134618830c2),(290,p 0x74e5a862d22d682a990628f2c518828c2),(145,p 0x74e5a862d22d682a990628d2c518828c2),(869,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10609 : Forces 15 137 12 [1,3,0,0,6,0,0,9,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4777 : Forces 15 137 11 [1,3,0,0,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step10603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10604⟩, step10605⟩, True.intro⟩, step10606⟩, step10607⟩, True.intro⟩, step10608⟩, True.intro⟩, step10609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2279 : Forces 15 137 10 [1,3,0,0,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step4770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4771⟩, step4772⟩, True.intro⟩, step4773⟩, step4774⟩, True.intro⟩, step4775⟩, True.intro⟩, step4776⟩, step4777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4778 : Forces 15 137 11 [1,3,0,0,6,0,0,0,9,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa990628f34518828c2),(2,p 0x3ae96b50b5a4aa688e628d24418820c2),(2,p 0x74b5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step10610 : Forces 15 137 12 [1,3,10,0,6,0,0,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d54c831478c41852082902),(2,p 0x1d74b5a85ad255344731468841842082102),(2,p 0x3a5ad64d13c63142108)] ?_
  decide +kernel

theorem step10611 : Forces 15 137 12 [1,3,10,11,6,0,0,0,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step10612 : Forces 15 137 12 [1,3,10,0,6,11,0,0,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step20014 : Forces 15 137 13 [1,3,10,0,6,0,11,0,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step20015 : Forces 15 137 13 [1,3,10,12,6,0,11,0,9,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step20016 : Forces 15 137 13 [1,3,10,0,6,12,11,0,9,8,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x75d396a1cb4972d0714830a41478e41862083102),(2,p 0x75d396a1cb497290712830941478c41862083102),(2,p 0x3a5ad64c841c2108)] ?_
  decide +kernel

theorem step38837 : Forces 15 137 16 [1,3,10,0,6,0,11,12,9,8,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step38838 : Forces 15 137 16 [1,3,10,15,6,0,11,12,9,8,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step38839 : Forces 15 137 16 [1,3,10,0,6,15,11,12,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step38840 : Forces 15 137 16 [1,3,10,0,6,0,11,12,9,8,15,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step38841 : Forces 15 137 16 [1,3,10,0,6,0,11,12,9,8,0,15,5,2] [] Required := by
  refine priced 10001 [(455,p 0xe9cb50c5a45ad04c831468a41852082902),(454,p 0x74c5a85ad244731468a41852082902),(1818,p 0x5ad63463142108)] ?_
  decide +kernel

theorem step36022 : Forces 15 137 15 [1,3,10,0,6,0,11,12,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step38837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38838⟩, True.intro⟩, step38839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38840⟩, step38841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30068 : Forces 15 137 14 [1,3,10,0,6,0,11,12,9,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36022
  decide +kernel

theorem step20017 : Forces 15 137 13 [1,3,10,0,6,0,11,12,9,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30068
  decide +kernel

theorem step20018 : Forces 15 137 13 [1,3,10,0,6,0,11,0,9,8,12,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step20019 : Forces 15 137 13 [1,3,10,0,6,0,11,0,9,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step10613 : Forces 15 137 12 [1,3,10,0,6,0,11,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step20014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20015⟩, True.intro⟩, step20016⟩, True.intro⟩, step20017⟩, True.intro⟩, True.intro⟩, step20018⟩, step20019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20020 : Forces 15 137 13 [1,3,10,0,6,0,0,11,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b4154c831478c41852082902),(2,p 0x75d2d6a16b49344731468841842082102),(2,p 0xe96b5913c63142108)] ?_
  decide +kernel

theorem step20021 : Forces 15 137 13 [1,3,10,12,6,0,0,11,9,8,0,0,5,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step20022 : Forces 15 137 13 [1,3,10,0,6,12,0,11,9,8,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x75d396a18b48b5a0a92730839478c41862083102),(370,p 0x3a5ad64473982108),(1482,p 0x64b5ac39ce)] ?_
  decide +kernel

theorem step38842 : Forces 15 137 16 [1,3,10,0,6,0,12,11,9,8,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step38843 : Forces 15 137 16 [1,3,10,15,6,0,12,11,9,8,0,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step38844 : Forces 15 137 16 [1,3,10,0,6,15,12,11,9,8,0,0,5,2] [] Required := by
  refine priced 10001 [(482,p 0xeba72d4396916b40b59c78c41862083102),(241,p 0x75d396a18b48b5a078c41862083102),(602,p 0x74b5ac2108)] ?_
  decide +kernel

theorem step38845 : Forces 15 137 16 [1,3,10,0,6,0,12,11,9,8,15,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step38846 : Forces 15 137 16 [1,3,10,0,6,0,12,11,9,8,0,15,5,2] [] Required := by
  refine collision 7 9 11 13 20 ?_
  decide +kernel

theorem step36023 : Forces 15 137 15 [1,3,10,0,6,0,12,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step38842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38843⟩, True.intro⟩, step38844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38845⟩, step38846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30069 : Forces 15 137 14 [1,3,10,0,6,0,12,11,9,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36023
  decide +kernel

theorem step20023 : Forces 15 137 13 [1,3,10,0,6,0,12,11,9,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30069
  decide +kernel

theorem step20024 : Forces 15 137 13 [1,3,10,0,6,0,0,11,9,8,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step20025 : Forces 15 137 13 [1,3,10,0,6,0,0,11,9,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step10614 : Forces 15 137 12 [1,3,10,0,6,0,0,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step20020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20021⟩, True.intro⟩, step20022⟩, step20023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20024⟩, step20025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10615 : Forces 15 137 12 [1,3,10,0,6,0,0,0,9,8,11,0,5,2] [] Required := by
  refine priced 10000 [(517,p 0xe9cc58e62873125d754931478c41862083102),(173,p 0xe9cc58e62873125d54c831468c41852082902),(172,p 0xe9cc58e62863125d544831468a41852082902)] ?_
  decide +kernel

theorem step10616 : Forces 15 137 12 [1,3,10,0,6,0,0,0,9,8,0,11,5,2] [] Required := by
  refine priced 9999 [(278,p 0x74e5a872d25d54c831468a41852082902),(555,p 0x74c5a85ad25533c731468a41852082902),(2500,p 0x5ad644f3463142108)] ?_
  decide +kernel

theorem step4779 : Forces 15 137 11 [1,3,10,0,6,0,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step10610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10611⟩, True.intro⟩, step10612⟩, step10613⟩, step10614⟩, True.intro⟩, True.intro⟩, step10615⟩, step10616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4780 : Forces 15 137 11 [1,3,0,10,6,0,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 9996 [(121,p 0x1d74e5a86ad25d5549314418834618830c2),(727,p 0x1d74e5a862d25d54c8314398834518828c2),(182,p 0xeb25ad45533c731431882c418820c2),(243,p 0x318c2239ce)] ?_
  decide +kernel

theorem step4781 : Forces 15 137 11 [1,3,0,0,6,10,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 10006 [(240,p 0x1d74e5a872d25d528e614729134618830c2),(479,p 0x1d74e5a872d25d524e612728f34618830c2),(119,p 0xeb25ad44d11ce60e72891c318818c2),(300,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step10617 : Forces 15 137 12 [1,3,0,0,6,0,10,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step20026 : Forces 15 137 13 [1,3,11,0,6,0,10,0,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step20027 : Forces 15 137 13 [1,3,11,12,6,0,10,0,9,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step20028 : Forces 15 137 13 [1,3,11,0,6,12,10,0,9,8,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x75d396a1cb4972d0714830a41478e41862083102),(2,p 0x75d396a1cb497290712830941478c41862083102),(2,p 0x3a5ad64c841c2108)] ?_
  decide +kernel

theorem step30070 : Forces 15 137 14 [1,3,11,0,6,0,10,12,9,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step30071 : Forces 15 137 14 [1,3,11,13,6,0,10,12,9,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a099062873103186),(2,p 0x1d74b5a85ad24473143188),(2,p 0x1d2d6b1e318a)] ?_
  decide +kernel

theorem step30072 : Forces 15 137 14 [1,3,11,0,6,13,10,12,9,8,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step30073 : Forces 15 137 14 [1,3,11,0,6,0,10,12,9,8,13,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step30074 : Forces 15 137 14 [1,3,11,0,6,0,10,12,9,8,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step20029 : Forces 15 137 13 [1,3,11,0,6,0,10,12,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step30070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30071⟩, True.intro⟩, step30072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30073⟩, step30074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20030 : Forces 15 137 13 [1,3,11,0,6,0,10,0,9,8,12,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step20031 : Forces 15 137 13 [1,3,11,0,6,0,10,0,9,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step10618 : Forces 15 137 12 [1,3,11,0,6,0,10,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step20026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20027⟩, True.intro⟩, step20028⟩, True.intro⟩, step20029⟩, True.intro⟩, True.intro⟩, step20030⟩, step20031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10619 : Forces 15 137 12 [1,3,0,11,6,0,10,0,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step10620 : Forces 15 137 12 [1,3,0,0,6,11,10,0,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step20032 : Forces 15 137 13 [1,3,0,0,6,0,10,11,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a0990628f34518828c2),(2,p 0x3ae96b50b5a488e628d24418820c2),(2,p 0x74b5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step30075 : Forces 15 137 14 [1,3,12,0,6,0,10,11,9,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step30076 : Forces 15 137 14 [1,3,12,13,6,0,10,11,9,8,0,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step30077 : Forces 15 137 14 [1,3,12,0,6,13,10,11,9,8,0,0,5,2] [] Required := by
  refine priced 9996 [(650,p 0xeba72d4396916b40b59c78e41862083102),(163,p 0x7572d6a122106),(569,p 0x74b5ac2108)] ?_
  decide +kernel

theorem step30078 : Forces 15 137 14 [1,3,12,0,6,0,10,11,9,8,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step30079 : Forces 15 137 14 [1,3,12,0,6,0,10,11,9,8,0,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step20033 : Forces 15 137 13 [1,3,12,0,6,0,10,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step30075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30076⟩, True.intro⟩, step30077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30078⟩, step30079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20034 : Forces 15 137 13 [1,3,0,12,6,0,10,11,9,8,0,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0x3ae9cb50c5a45ad04c8314398834518828c2),(172,p 0x1d74c5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step20035 : Forces 15 137 13 [1,3,0,0,6,12,10,11,9,8,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step20036 : Forces 15 137 13 [1,3,0,0,6,0,10,11,9,8,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step20037 : Forces 15 137 13 [1,3,0,0,6,0,10,11,9,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step10621 : Forces 15 137 12 [1,3,0,0,6,0,10,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step20032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20033⟩, step20034⟩, True.intro⟩, step20035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20036⟩, step20037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10622 : Forces 15 137 12 [1,3,0,0,6,0,10,0,9,8,11,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41ca92628f34618830c2),(416,p 0xe9cc58e62873125ca41c990628f34518828c2)] ?_
  decide +kernel

theorem step20038 : Forces 15 137 13 [1,3,0,0,6,0,10,0,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step20039 : Forces 15 137 13 [1,3,12,0,6,0,10,0,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20040 : Forces 15 137 13 [1,3,0,12,6,0,10,0,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step20041 : Forces 15 137 13 [1,3,0,0,6,12,10,0,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step20042 : Forces 15 137 13 [1,3,0,0,6,0,10,12,9,8,0,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step20043 : Forces 15 137 13 [1,3,0,0,6,0,10,0,9,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10623 : Forces 15 137 12 [1,3,0,0,6,0,10,0,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step20038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20039⟩, step20040⟩, True.intro⟩, step20041⟩, True.intro⟩, step20042⟩, True.intro⟩, True.intro⟩, step20043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4782 : Forces 15 137 11 [1,3,0,0,6,0,10,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step10617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10618⟩, step10619⟩, True.intro⟩, step10620⟩, True.intro⟩, step10621⟩, True.intro⟩, True.intro⟩, step10622⟩, step10623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10624 : Forces 15 137 12 [1,3,0,0,6,0,0,10,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a990628f34518828c2),(2,p 0xeba5ad42d692688e628d24418820c2),(2,p 0x1d2d6b2278c62891c318818c2)] ?_
  decide +kernel

theorem step10625 : Forces 15 137 12 [1,3,11,0,6,0,0,10,9,8,0,0,5,2] [] Required := by
  refine priced 100 [(4,p 0xeba72d4396916b41754931478c41862083102),(1,p 0xeba72d4316916b4154c831468a41852082902),(3,p 0xeba6ad42d6916b4154c831468a41852082902),(6,p 0xe96b5913463142908)] ?_
  decide +kernel

theorem step10626 : Forces 15 137 12 [1,3,0,11,6,0,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step10627 : Forces 15 137 12 [1,3,0,0,6,11,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step10628 : Forces 15 137 12 [1,3,0,0,6,0,11,10,9,8,0,0,5,2] [] Required := by
  refine priced 10000 [(278,p 0xeba72d4396918b40b59ca94629134618830c2),(139,p 0x75d396a18b48b5a0990628d2c518828c2),(416,p 0x75d356a16b48b5a0990628d2c518828c2),(556,p 0x74b5ac68c628b1c318818c2)] ?_
  decide +kernel

theorem step10629 : Forces 15 137 12 [1,3,0,0,6,0,0,10,9,8,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step10630 : Forces 15 137 12 [1,3,0,0,6,0,0,10,9,8,0,11,5,2] [] Required := by
  refine priced 10004 [(145,p 0x74e5a872d235682ea94629134618830c2),(145,p 0x74e5a872d231682aa92629134618830c2),(290,p 0x74e5a862d22d682a990628f2c518828c2),(145,p 0x74e5a862d22d682a990628d2c518828c2),(869,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step4783 : Forces 15 137 11 [1,3,0,0,6,0,0,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step10624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10625⟩, step10626⟩, True.intro⟩, step10627⟩, step10628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step10629⟩, step10630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4784 : Forces 15 137 11 [1,3,0,0,6,0,0,0,9,8,10,0,5,2] [] Required := by
  refine priced 10000 [(253,p 0x1d398b1cc50e624baea94628f34618830c2),(127,p 0x1d398b1cc50e624baa992628f34518828c2),(190,p 0x1d398b1cc50e624baa990628f34518828c2),(189,p 0x1d398b1cc50c624baa990628f34518828c2),(127,p 0x1d398b1cc50c624baa990628d2c518828c2)] ?_
  decide +kernel

theorem step4785 : Forces 15 137 11 [1,3,0,0,6,0,0,0,9,8,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step2280 : Forces 15 137 10 [1,3,0,0,6,0,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step4778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4779⟩, step4780⟩, True.intro⟩, step4781⟩, step4782⟩, step4783⟩, True.intro⟩, True.intro⟩, step4784⟩, step4785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2281 : Forces 15 137 10 [1,3,0,0,6,0,0,0,0,8,9,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3a7316398a32baa990628f34518828c2),(434,p 0x398c2a9a278c62891c318818c2)] ?_
  decide +kernel

end Pure15L137
