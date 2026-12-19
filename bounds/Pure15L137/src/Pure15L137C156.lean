import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5586 : Forces 15 137 11 [1,3,0,0,0,8,0,6,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a49cc44f34518828c2),(2,p 0x3a73165d729282641cc3cd24418820c2),(2,p 0x731855525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step12759 : Forces 15 137 12 [1,3,10,0,0,8,0,6,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step12760 : Forces 15 137 12 [1,3,10,11,0,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(351,p 0xe9cc59d5cb4a0a9273111ca40c51862883142),(175,p 0xe9cc5995cb4a0990730d18a40a51852882942),(1404,p 0x1d318b2ea92941120e61a2948),(1052,p 0x2a4a52)] ?_
  decide +kernel

theorem step23028 : Forces 15 137 13 [1,3,10,0,11,8,0,6,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step23029 : Forces 15 137 13 [1,3,10,12,11,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step23030 : Forces 15 137 13 [1,3,10,0,11,8,12,6,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(625,p 0x74e62ceae5a50292712930949478c41862083102),(313,p 0xe98c5974c94a02108),(1562,p 0x1ac6174c94a02108)] ?_
  decide +kernel

theorem step39408 : Forces 15 137 16 [1,3,10,0,11,8,0,6,12,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39409 : Forces 15 137 16 [1,3,10,15,11,8,0,6,12,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41167 : Forces 15 137 17 [1,3,10,0,11,8,15,6,12,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41168 : Forces 15 137 17 [1,3,10,16,11,8,15,6,12,0,9,0,5,2] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step41169 : Forces 15 137 17 [1,3,10,0,11,8,15,6,12,16,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 34 ?_
  decide +kernel

theorem step41170 : Forces 15 137 17 [1,3,10,0,11,8,15,6,12,0,9,16,5,2] [] Required := by
  refine collision 5 7 11 14 23 ?_
  decide +kernel

theorem step39410 : Forces 15 137 16 [1,3,10,0,11,8,15,6,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41169⟩, True.intro⟩, step41170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41171 : Forces 15 137 17 [1,3,10,0,11,8,0,6,12,15,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step41172 : Forces 15 137 17 [1,3,10,16,11,8,0,6,12,15,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step41173 : Forces 15 137 17 [1,3,10,0,11,8,16,6,12,15,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step42254 : Forces 15 137 18 [1,3,10,0,11,8,0,6,12,15,9,16,5,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step42255 : Forces 15 137 18 [1,3,10,17,11,8,0,6,12,15,9,16,5,2] [] Required := by
  refine collision 1 4 10 13 30 ?_
  decide +kernel

theorem step42256 : Forces 15 137 18 [1,3,10,0,11,8,17,6,12,15,9,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step41174 : Forces 15 137 17 [1,3,10,0,11,8,0,6,12,15,9,16,5,2] [] Required := by
  refine splitGap ?_ step42254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42255⟩, True.intro⟩, True.intro⟩, step42256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39411 : Forces 15 137 16 [1,3,10,0,11,8,0,6,12,15,9,0,5,2] [] Required := by
  refine splitGap ?_ step41171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41172⟩, True.intro⟩, True.intro⟩, step41173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41175 : Forces 15 137 17 [1,3,10,0,11,8,0,6,12,0,9,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe98a48b520a92730839478c41852082902),(2,p 0xb96a48a520990730739468841842082102),(2,p 0x2a52924473982108)] ?_
  decide +kernel

theorem step41176 : Forces 15 137 17 [1,3,10,16,11,8,0,6,12,0,9,15,5,2] [] Required := by
  refine collision 1 4 10 13 29 ?_
  decide +kernel

theorem step41177 : Forces 15 137 17 [1,3,10,0,11,8,16,6,12,0,9,15,5,2] [] Required := by
  refine collision 6 8 11 14 22 ?_
  decide +kernel

theorem step41178 : Forces 15 137 17 [1,3,10,0,11,8,0,6,12,16,9,15,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x992730839468a41852082902),(526,p 0x4473982108)] ?_
  decide +kernel

theorem step39412 : Forces 15 137 16 [1,3,10,0,11,8,0,6,12,0,9,15,5,2] [] Required := by
  refine splitGap ?_ step41175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41176⟩, True.intro⟩, True.intro⟩, step41177⟩, True.intro⟩, True.intro⟩, step41178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36689 : Forces 15 137 15 [1,3,10,0,11,8,0,6,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39409⟩, True.intro⟩, True.intro⟩, step39410⟩, True.intro⟩, True.intro⟩, step39411⟩, True.intro⟩, step39412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31617 : Forces 15 137 14 [1,3,10,0,11,8,0,6,12,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36689
  decide +kernel

theorem step23031 : Forces 15 137 13 [1,3,10,0,11,8,0,6,12,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31617
  decide +kernel

theorem step23032 : Forces 15 137 13 [1,3,10,0,11,8,0,6,0,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step23033 : Forces 15 137 13 [1,3,10,0,11,8,0,6,0,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12761 : Forces 15 137 12 [1,3,10,0,11,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step23028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23029⟩, True.intro⟩, True.intro⟩, step23030⟩, True.intro⟩, step23031⟩, step23032⟩, True.intro⟩, step23033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23034 : Forces 15 137 13 [1,3,10,0,0,8,11,6,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e25262278c41852082902),(2,p 0x74e62cbae525025271e68841842082102),(2,p 0x731855525281a2108)] ?_
  decide +kernel

theorem step23035 : Forces 15 137 13 [1,3,10,12,0,8,11,6,0,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step23036 : Forces 15 137 13 [1,3,10,0,12,8,11,6,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(625,p 0x74e62ceae5a50292712930949478c41862083102),(313,p 0xe98c5974c94a02108),(1562,p 0x1ac6174c94a02108)] ?_
  decide +kernel

theorem step23037 : Forces 15 137 13 [1,3,10,0,0,8,11,6,12,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x63182d4a1a2108)] ?_
  decide +kernel

theorem step23038 : Forces 15 137 13 [1,3,10,0,0,8,11,6,0,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step23039 : Forces 15 137 13 [1,3,10,0,0,8,11,6,0,0,9,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step12762 : Forces 15 137 12 [1,3,10,0,0,8,11,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step23034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23035⟩, step23036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23037⟩, step23038⟩, True.intro⟩, step23039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23040 : Forces 15 137 13 [1,3,10,0,0,8,0,6,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step23041 : Forces 15 137 13 [1,3,10,12,0,8,0,6,11,0,9,0,5,2] [] Required := by
  refine priced 10001 [(217,p 0x74e62ce98a48b52099273111ca40c51862883142),(218,p 0x74e62cb96a48b520992730f18a40a51852882942),(1087,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step39413 : Forces 15 137 16 [1,3,10,0,12,8,0,6,11,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39414 : Forces 15 137 16 [1,3,10,15,12,8,0,6,11,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41179 : Forces 15 137 17 [1,3,10,0,12,8,15,6,11,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41180 : Forces 15 137 17 [1,3,10,16,12,8,15,6,11,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step42483 : Forces 15 137 19 [1,3,10,0,12,8,15,6,11,16,9,0,5,2] [18] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42484 : Forces 15 137 19 [1,3,10,18,12,8,15,6,11,16,9,0,5,2] [] Required := by
  refine collision 2 6 6 10 48 ?_
  decide +kernel

theorem step42485 : Forces 15 137 19 [1,3,10,0,12,8,15,6,11,16,9,18,5,2] [] Required := by
  refine collision 9 11 11 14 25 ?_
  decide +kernel

theorem step42257 : Forces 15 137 18 [1,3,10,0,12,8,15,6,11,16,9,0,5,2] [] Required := by
  refine splitGap ?_ step42483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41181 : Forces 15 137 17 [1,3,10,0,12,8,15,6,11,16,9,0,5,2] [] Required := by
  refine advance 7 9 ?_ step42257
  decide +kernel

theorem step41182 : Forces 15 137 17 [1,3,10,0,12,8,15,6,11,0,9,16,5,2] [] Required := by
  refine collision 5 7 11 14 23 ?_
  decide +kernel

theorem step39415 : Forces 15 137 16 [1,3,10,0,12,8,15,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41181⟩, True.intro⟩, step41182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41183 : Forces 15 137 17 [1,3,10,0,12,8,0,6,11,15,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step41184 : Forces 15 137 17 [1,3,10,16,12,8,0,6,11,15,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step41185 : Forces 15 137 17 [1,3,10,0,12,8,16,6,11,15,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step41186 : Forces 15 137 17 [1,3,10,0,12,8,0,6,11,15,9,16,5,2] [] Required := by
  refine collision 7 10 10 14 32 ?_
  decide +kernel

theorem step39416 : Forces 15 137 16 [1,3,10,0,12,8,0,6,11,15,9,0,5,2] [] Required := by
  refine splitGap ?_ step41183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41184⟩, True.intro⟩, True.intro⟩, step41185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39417 : Forces 15 137 16 [1,3,10,0,12,8,0,6,11,0,9,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step36690 : Forces 15 137 15 [1,3,10,0,12,8,0,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39414⟩, True.intro⟩, True.intro⟩, step39415⟩, True.intro⟩, True.intro⟩, step39416⟩, True.intro⟩, step39417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31618 : Forces 15 137 14 [1,3,10,0,12,8,0,6,11,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36690
  decide +kernel

theorem step23042 : Forces 15 137 13 [1,3,10,0,12,8,0,6,11,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31618
  decide +kernel

theorem step23043 : Forces 15 137 13 [1,3,10,0,0,8,12,6,11,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9229481e68841842082102),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step23044 : Forces 15 137 13 [1,3,10,0,0,8,0,6,11,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc51524e62268a41852082902)] ?_
  decide +kernel

theorem step23045 : Forces 15 137 13 [1,3,10,0,0,8,0,6,11,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step12763 : Forces 15 137 12 [1,3,10,0,0,8,0,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step23040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23041⟩, step23042⟩, True.intro⟩, step23043⟩, True.intro⟩, True.intro⟩, step23044⟩, True.intro⟩, step23045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12764 : Forces 15 137 12 [1,3,10,0,0,8,0,6,0,11,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step12765 : Forces 15 137 12 [1,3,10,0,0,8,0,6,0,0,9,11,5,2] [] Required := by
  refine priced 10000 [(1579,p 0x32a92941120e61e58841842082102),(526,p 0x2ea9294111ce61a2108),(527,p 0xaaa4a501ce71a2108),(1052,p 0x5532528162108)] ?_
  decide +kernel

theorem step5587 : Forces 15 137 11 [1,3,10,0,0,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12760⟩, step12761⟩, True.intro⟩, step12762⟩, True.intro⟩, step12763⟩, step12764⟩, True.intro⟩, step12765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5588 : Forces 15 137 11 [1,3,0,10,0,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x1d398b3ae98941728e626414834618830c2),(1,p 0x1d398b3ac96941524e622394834618830c2),(2,p 0x1d398b3ab96941524e622394834518828c2),(3,p 0x1d398b32b94941320e61e314824418820c2),(3,p 0x1d398b2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step12766 : Forces 15 137 12 [1,3,0,0,10,8,0,6,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23046 : Forces 15 137 13 [1,3,11,0,10,8,0,6,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step23047 : Forces 15 137 13 [1,3,11,12,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step23048 : Forces 15 137 13 [1,3,11,0,10,8,12,6,0,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step23049 : Forces 15 137 13 [1,3,11,0,10,8,0,6,12,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step23050 : Forces 15 137 13 [1,3,11,0,10,8,0,6,0,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step23051 : Forces 15 137 13 [1,3,11,0,10,8,0,6,0,0,9,12,5,2] [] Required := by
  refine priced 3 [(1,p 0x2ea9294111ce6162106)] ?_
  decide +kernel

theorem step12767 : Forces 15 137 12 [1,3,11,0,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step23046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23047⟩, True.intro⟩, True.intro⟩, step23048⟩, True.intro⟩, step23049⟩, step23050⟩, True.intro⟩, step23051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12768 : Forces 15 137 12 [1,3,0,11,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0xe9cc59d64b4a0a92730939441c834618830c2),(313,p 0xe9cc59d64b4a0a92730839439c834518828c2),(312,p 0xe9cc59d5cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12769 : Forces 15 137 12 [1,3,0,0,10,8,11,6,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(233,p 0xe9cc59d64b4a05a4e292612929134618830c2),(232,p 0xe9cc59d5cb4a0524e252612928f34518828c2),(233,p 0x74e62ceae5a50292712930f2c518828c2),(232,p 0x74e62ccae5250252712930d24418820c2),(465,p 0x1d318b2e99294091c318818c2)] ?_
  decide +kernel

theorem step23052 : Forces 15 137 13 [1,3,0,0,10,8,0,6,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31619 : Forces 15 137 14 [1,3,12,0,10,8,0,6,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31620 : Forces 15 137 14 [1,3,12,13,10,8,0,6,11,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31621 : Forces 15 137 14 [1,3,12,0,10,8,13,6,11,0,9,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1d398b3a6a922d4816a38a51878c41862083102),(967,p 0x74e62cb96a48a52068841842082102),(645,p 0xc6305294)] ?_
  decide +kernel

theorem step31622 : Forces 15 137 14 [1,3,12,0,10,8,0,6,11,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31623 : Forces 15 137 14 [1,3,12,0,10,8,0,6,11,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step23053 : Forces 15 137 13 [1,3,12,0,10,8,0,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31620⟩, True.intro⟩, True.intro⟩, step31621⟩, True.intro⟩, True.intro⟩, step31622⟩, True.intro⟩, step31623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23054 : Forces 15 137 13 [1,3,0,12,10,8,0,6,11,0,9,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x74e62ce9ca48c520a94730939441c834618830c2),(219,p 0x74e62ce9ca48c520a92730939441c834618830c2),(131,p 0x74e62ce98a48b520a92730939441c834618830c2),(44,p 0x74e62ce98a48b520992730839439c834618830c2),(614,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step23055 : Forces 15 137 13 [1,3,0,0,10,8,12,6,11,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step23056 : Forces 15 137 13 [1,3,0,0,10,8,0,6,11,12,9,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step23057 : Forces 15 137 13 [1,3,0,0,10,8,0,6,11,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step12770 : Forces 15 137 12 [1,3,0,0,10,8,0,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step23052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23053⟩, step23054⟩, True.intro⟩, True.intro⟩, step23055⟩, True.intro⟩, True.intro⟩, step23056⟩, True.intro⟩, step23057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12771 : Forces 15 137 12 [1,3,0,0,10,8,0,6,0,11,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step12772 : Forces 15 137 12 [1,3,0,0,10,8,0,6,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step5589 : Forces 15 137 11 [1,3,0,0,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12767⟩, step12768⟩, True.intro⟩, True.intro⟩, step12769⟩, True.intro⟩, step12770⟩, step12771⟩, True.intro⟩, step12772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5590 : Forces 15 137 11 [1,3,0,0,0,8,10,6,0,0,9,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x1d398b3ab96940a49c4a4c44f34518828c2),(1,p 0x1d398b3ab96940a49c4a4c44f2c518828c2),(3,p 0x1d398b32b94940949c4a4c44d24418820c2),(1,p 0x318c2e4a522c91c318818c2)] ?_
  decide +kernel

theorem step12773 : Forces 15 137 12 [1,3,0,0,0,8,0,6,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step23058 : Forces 15 137 13 [1,3,11,0,0,8,0,6,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step23059 : Forces 15 137 13 [1,3,11,12,0,8,0,6,10,0,9,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x3a731664b5245a904c939878c520528c2944),(527,p 0x3a73165cb5245a904c939878c520528c2944),(526,p 0x1d398b2e5a922d482641cc3462902946)] ?_
  decide +kernel

theorem step31624 : Forces 15 137 14 [1,3,11,0,12,8,0,6,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31625 : Forces 15 137 14 [1,3,11,13,12,8,0,6,10,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31626 : Forces 15 137 14 [1,3,11,0,12,8,13,6,10,0,9,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1d398b3a6a922d4816a38a51878c41862083102),(967,p 0x74e62cb96a48a52068841842082102),(645,p 0xc6305294)] ?_
  decide +kernel

theorem step31627 : Forces 15 137 14 [1,3,11,0,12,8,0,6,10,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31628 : Forces 15 137 14 [1,3,11,0,12,8,0,6,10,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step23060 : Forces 15 137 13 [1,3,11,0,12,8,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31625⟩, True.intro⟩, True.intro⟩, step31626⟩, True.intro⟩, True.intro⟩, step31627⟩, True.intro⟩, step31628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23061 : Forces 15 137 13 [1,3,11,0,0,8,12,6,10,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9229481e68841842082102),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step23062 : Forces 15 137 13 [1,3,11,0,0,8,0,6,10,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc51524e62268a41852082902)] ?_
  decide +kernel

theorem step23063 : Forces 15 137 13 [1,3,11,0,0,8,0,6,10,0,9,12,5,2] [] Required := by
  refine priced 10000 [(690,p 0x192d4914a41320e61e68841842082102),(344,p 0x172d4914a41320e61e68841842082102),(690,p 0x172d4914a41120e61a58841842082102),(345,p 0xa94a4911ce61a2108)] ?_
  decide +kernel

theorem step12774 : Forces 15 137 12 [1,3,11,0,0,8,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step23058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23059⟩, step23060⟩, True.intro⟩, step23061⟩, True.intro⟩, True.intro⟩, step23062⟩, True.intro⟩, step23063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12775 : Forces 15 137 12 [1,3,0,11,0,8,0,6,10,0,9,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step23064 : Forces 15 137 13 [1,3,0,0,11,8,0,6,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23065 : Forces 15 137 13 [1,3,12,0,11,8,0,6,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step23066 : Forces 15 137 13 [1,3,0,12,11,8,0,6,10,0,9,0,5,2] [] Required := by
  refine priced 9997 [(278,p 0x74e62ce9ca48c520a92730939441c834618830c2),(555,p 0x74e62ce98a48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step23067 : Forces 15 137 13 [1,3,0,0,11,8,12,6,10,0,9,0,5,2] [] Required := by
  refine priced 10000 [(789,p 0x1d398b3a5a922d4814a38f2c518828c2),(264,p 0xe9cc5972d4914a40d24418820c2),(263,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step23068 : Forces 15 137 13 [1,3,0,0,11,8,0,6,10,12,9,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step23069 : Forces 15 137 13 [1,3,0,0,11,8,0,6,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12776 : Forces 15 137 12 [1,3,0,0,11,8,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step23064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23065⟩, step23066⟩, True.intro⟩, True.intro⟩, step23067⟩, True.intro⟩, True.intro⟩, step23068⟩, True.intro⟩, step23069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12777 : Forces 15 137 12 [1,3,0,0,0,8,11,6,10,0,9,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step12778 : Forces 15 137 12 [1,3,0,0,0,8,0,6,10,11,9,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step12779 : Forces 15 137 12 [1,3,0,0,0,8,0,6,10,0,9,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5591 : Forces 15 137 11 [1,3,0,0,0,8,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12774⟩, step12775⟩, step12776⟩, True.intro⟩, step12777⟩, True.intro⟩, True.intro⟩, step12778⟩, True.intro⟩, step12779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5592 : Forces 15 137 11 [1,3,0,0,0,8,0,6,0,10,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a49cc44d2c518828c2)] ?_
  decide +kernel

theorem step5593 : Forces 15 137 11 [1,3,0,0,0,8,0,6,0,0,9,10,5,2] [] Required := by
  refine priced 10003 [(95,p 0x75d35282e51cc4d134618830c2),(191,p 0x75d31282a49cc4cf34618830c2),(333,p 0x6d729282641cc3cd24418820c2),(333,p 0x5d729282641cc3cd24418820c2),(858,p 0x5d325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step2461 : Forces 15 137 10 [1,3,0,0,0,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step5586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5587⟩, step5588⟩, step5589⟩, True.intro⟩, step5590⟩, True.intro⟩, step5591⟩, step5592⟩, True.intro⟩, step5593⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
