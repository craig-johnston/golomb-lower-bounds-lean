import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5163 : Forces 16 158 11 [1,6,0,0,0,0,8,0,4,0,0,0,9,3,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7cc524b9683954cf34618830c2),(4,p 0x7df6cc524b94839344f34518828c2),(4,p 0x7d95cb524a9283913cb24418820c2),(2,p 0x657294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step5164 : Forces 16 158 11 [1,6,10,0,0,0,8,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x32b94a5084206962108)] ?_
  decide +kernel

theorem step5165 : Forces 16 158 11 [1,6,0,10,0,0,8,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 10005 [(179,p 0x3efbe7a9264b41cba649483c718838c2),(446,p 0x3efb262925ca41c99e39482c518828c2),(45,p 0x3edae5a9254941c89e31482c418820c2),(178,p 0x3ecae5a9254941c89e31482c418820c2),(45,p 0x3ecae5a9254941c89e314824418820c2),(223,p 0x3ecae5a9254941c89e294824418820c2),(134,p 0x2e529434529418c6)] ?_
  decide +kernel

theorem step10676 : Forces 16 158 12 [1,6,0,0,10,0,8,0,4,0,0,0,9,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step10677 : Forces 16 158 12 [1,6,11,0,10,0,8,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 10001 [(357,p 0x1f7db31492e520e4c831478c41852082902),(714,p 0x1f6572d492a4a0e3c731458a41842082102),(358,p 0x7d95cb524992838f1cc5162106),(714,p 0x65754a5244a103c63142108)] ?_
  decide +kernel

theorem step10678 : Forces 16 158 12 [1,6,0,11,10,0,8,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 10001 [(46,p 0x1f7df3d492e5a0e5ca31449883c718838c2),(737,p 0x1f7db31492e520e4c8314398834518828c2),(139,p 0x1f6572d492e520e4c731439882c518828c2),(46,p 0x1f6572d492a520e44731439882c518828c2),(46,p 0xfb2b96a495250722398a24418820c2)] ?_
  decide +kernel

theorem step10679 : Forces 16 158 12 [1,6,0,0,10,11,8,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 10002 [(331,p 0x1f7df3d492e5a0e29061482933c718838c2),(199,p 0x1f7d92d492a520e250610828f34518828c2),(265,p 0xfb2b96a493250710830b24318818c2),(265,p 0x7d95cb524992838b1c318818c2),(265,p 0x195d5294912840b1c318818c2),(397,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step10680 : Forces 16 158 12 [1,6,0,0,10,0,8,11,4,0,0,0,9,3,2] [] Required := by
  refine priced 25 [(1,p 0x1f7db314916a40a51c992628f34518828c2),(1,p 0x1f7d92d4916a40a51c990628f2c518828c2),(1,p 0xfb2b96a48a52088e628b2c318818c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step10681 : Forces 16 158 12 [1,6,0,0,10,0,8,0,4,11,0,0,9,3,2] [] Required := by
  refine priced 10003 [(164,p 0x1f7cf5a87ad264b41ca9462913c618830c2),(164,p 0x1f7cf5a87ad25cb41ca92628f34618830c2),(492,p 0x1f64b5a85ad254941c78e628d2c418820c2),(410,p 0x1f64b5a85ad254941c78e628b24318818c2),(81,p 0xc96b58942078c628b1c318818c2),(574,p 0xb5ac421018c61218c6)] ?_
  decide +kernel

theorem step10682 : Forces 16 158 12 [1,6,0,0,10,0,8,0,4,0,11,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x1f3d8b3262925ca41c990628f2c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step10683 : Forces 16 158 12 [1,6,0,0,10,0,8,0,4,0,0,11,9,3,2] [] Required := by
  refine priced 9999 [(88,p 0xfbe7a9264b41ca94628f3c618830c2),(620,p 0xfb662925ca41c990628f34518828c2),(354,p 0xcae5a9254941c88e628b24418820c2),(177,p 0x2ea94a48942078c62891c318818c2)] ?_
  decide +kernel

theorem step5166 : Forces 16 158 11 [1,6,0,0,10,0,8,0,4,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step10676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10677⟩, step10678⟩, True.intro⟩, step10679⟩, True.intro⟩, step10680⟩, True.intro⟩, step10681⟩, step10682⟩, step10683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5167 : Forces 16 158 11 [1,6,0,0,0,10,8,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 9999 [(176,p 0x3efbe7a9264b41c5a0c5533c718838c2),(177,p 0x3efbe72925cb41c520c4cf3c618830c2),(471,p 0x3eeae5a9254941c4a0c3cd2c418820c2),(117,p 0x3edae5a9254941c4a0c3cd24418820c2),(59,p 0x65754a5244a103491c318818c2),(294,p 0x65754a52442102c91c318818c2)] ?_
  decide +kernel

theorem step5168 : Forces 16 158 11 [1,6,0,0,0,0,8,10,4,0,0,0,9,3,2] [] Required := by
  refine collision 7 9 12 15 14 ?_
  decide +kernel

theorem step5169 : Forces 16 158 11 [1,6,0,0,0,0,8,0,4,10,0,0,9,3,2] [] Required := by
  refine collision 8 10 12 15 14 ?_
  decide +kernel

theorem step10684 : Forces 16 158 12 [1,6,0,0,0,0,8,0,4,0,10,0,9,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step10685 : Forces 16 158 12 [1,6,11,0,0,0,8,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 10001 [(833,p 0x1f358b2e5a924c941c79e58841842082102),(834,p 0x1d318b2e5a924c941c79e58841842082102),(1666,p 0xc630a94a4894207962108)] ?_
  decide +kernel

theorem step10686 : Forces 16 158 12 [1,6,0,11,0,0,8,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 204 [(4,p 0x1f3d8b3e7a9264b41cba649483c718838c2),(3,p 0x1f3d8b3662925ca41c99e39482c518828c2),(9,p 0x1f3d8b325a925ca41c99e39482c518828c2),(2,p 0x1f318b2e5a9254941c89e294824418820c2),(4,p 0x1b318b2e5a924c941c79a294824418820c2)] ?_
  decide +kernel

theorem step10687 : Forces 16 158 12 [1,6,0,0,11,0,8,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x1f3d8b3262925ca41c990628f2c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step19675 : Forces 16 158 14 [1,6,0,0,0,11,8,0,4,0,10,0,9,3,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step19676 : Forces 16 158 14 [1,6,13,0,0,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step19677 : Forces 16 158 14 [1,6,0,13,0,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 9998 [(123,p 0xf9ec59f3d49325a0e2d062649483c718838c2),(165,p 0xf9ec59f3d492e5a0e29062639483c618830c2),(329,p 0xf9cc5972d492a4a0e25061e31482c418820c2),(494,p 0xf9ac5972d492a4a0e25061e314824418820c2),(741,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step19678 : Forces 16 158 14 [1,6,0,0,13,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 25 [(1,p 0xf9ec59f3d49325a0e2d061482933c718838c2),(1,p 0x7cf62cb96a495250712830d2c418820c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step19679 : Forces 16 158 14 [1,6,0,0,0,11,8,13,4,0,10,0,9,3,2] [] Required := by
  refine priced 10004 [(244,p 0xf9ec59f394916a40b51c528c4cf34618830c2),(488,p 0x7cf62cc98a48b520528e44f34518828c2),(244,p 0x3e63165cb52452903cb24418820c2),(244,p 0x318c2a52922c91c318818c2)] ?_
  decide +kernel

theorem step19680 : Forces 16 158 14 [1,6,0,0,0,11,8,0,4,13,10,0,9,3,2] [] Required := by
  refine priced 10004 [(122,p 0xf9ec58f6287b1264b41c5a0c4cf3c618830c2),(488,p 0xf9ec58f62863125cb41c520c4cf34618830c2),(244,p 0x3e631654941c420c3cb24418820c2),(366,p 0xc63042102c91c318818c2),(365,p 0x2108)] ?_
  decide +kernel

theorem step19681 : Forces 16 158 14 [1,6,0,0,0,11,8,0,4,0,10,13,9,3,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step16718 : Forces 16 158 13 [1,6,0,0,0,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step19675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19676⟩, step19677⟩, step19678⟩, True.intro⟩, True.intro⟩, step19679⟩, True.intro⟩, step19680⟩, True.intro⟩, step19681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10688 : Forces 16 158 12 [1,6,0,0,0,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine advance 12 14 ?_ step16718
  decide +kernel

theorem step10689 : Forces 16 158 12 [1,6,0,0,0,0,8,11,4,0,10,0,9,3,2] [] Required := by
  refine priced 10004 [(244,p 0x1f3d8b3e72922d4816a3954cf34618830c2),(488,p 0x1f3d8b3262922d4814a39344f34518828c2),(244,p 0xf98c5972d4914a4113cb24418820c2),(244,p 0xc630a94a48f2c91c318818c2)] ?_
  decide +kernel

theorem step10690 : Forces 16 158 12 [1,6,0,0,0,0,8,0,4,11,10,0,9,3,2] [] Required := by
  refine priced 10001 [(240,p 0x1f3d8b1ec50f624c9683975533c618830c2),(337,p 0x1f3d8b1ec50f624b9683953cf34518828c2),(529,p 0x318c12840f2c91c318818c2),(913,p 0x21081a59218c6),(96,p 0x18c61218c6),(914,p 0x1218c6)] ?_
  decide +kernel

theorem step10691 : Forces 16 158 12 [1,6,0,0,0,0,8,0,4,0,10,11,9,3,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step5170 : Forces 16 158 11 [1,6,0,0,0,0,8,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step10684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10685⟩, step10686⟩, step10687⟩, step10688⟩, True.intro⟩, step10689⟩, True.intro⟩, step10690⟩, True.intro⟩, step10691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5171 : Forces 16 158 11 [1,6,0,0,0,0,8,0,4,0,0,10,9,3,2] [] Required := by
  refine priced 10004 [(244,p 0x1f7ce524b9683954cf34618830c2),(488,p 0x1f64c524b94839344f34518828c2),(244,p 0x195cb524a9283913cb24418820c2),(244,p 0x5d5294912840f2c91c318818c2)] ?_
  decide +kernel

theorem step1978 : Forces 16 158 10 [1,6,0,0,0,0,8,0,4,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step5163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5164⟩, step5165⟩, step5166⟩, step5167⟩, True.intro⟩, step5168⟩, True.intro⟩, step5169⟩, step5170⟩, step5171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step873 : Forces 16 158 9 [1,6,0,0,0,0,0,8,4,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(152,p 0x1f7df7cd52462905d54d134618830c2),(151,p 0x1f7df74c52462905554cf34618830c2),(455,p 0x1f7df64b5245a9055344d2c518828c2),(151,p 0x1f7d95cb5245a904d33cd24418820c2),(152,p 0x1f7d95cb52452904d134b24418820c2),(151,p 0xfb2baa52923cd3491c318818c2)] ?_
  decide +kernel

theorem step874 : Forces 16 158 9 [1,6,0,0,0,0,0,0,4,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(32,p 0x1f7df3d6a1eb4995d55533c718838c2),(111,p 0x1f7df3d6a1eb4995d55513c718838c2),(127,p 0x1f7df3d6a1eb4995d55513c618830c2),(111,p 0x1f7df3d6a1eb4995d554f3c618830c2),(127,p 0x1f7db316a18b4975533cd2c518828c2),(63,p 0x1f7db316a18b4955513cd2c518828c2),(112,p 0x1f7d92d6a16b4954d13cd24418820c2),(142,p 0x1f7d92d6a16b4954d13cb24418820c2),(48,p 0x1f7d72d6a16b4954cf34b24418820c2),(64,p 0x1f7d72d6a16b49544f34b24418820c2),(47,p 0x1f6d72d6a16b49544f34b24418820c2),(191,p 0x3ec96b5913cd2c91c318818c2)] ?_
  decide +kernel

theorem step1979 : Forces 16 158 10 [1,6,0,0,0,0,0,0,4,0,8,0,0,3,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4975d54cf34618830c2),(4,p 0x1f7cf62cd98a49755344f34518828c2),(4,p 0x1f7cc62cb96a4954d13cb24418820c2),(2,p 0x1f318c14a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step1980 : Forces 16 158 10 [1,6,9,0,0,0,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0xfbe7b1664c524baa9a278c41852082902),(476,p 0xfbe7b1664c524baa99e68a41852082902),(477,p 0x3e63185ca52499e79a2108),(476,p 0x1e318c)] ?_
  decide +kernel

theorem step1981 : Forces 16 158 10 [1,6,0,9,0,0,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(69,p 0xfbe7b167cf524caeba649483c718838c2),(23,p 0xfbe7b167cd524baeaa6394834618830c2),(115,p 0xfbe7b166cc524baeaa6394834618830c2),(575,p 0xfbe7b1664c524baa99e39482c518828c2),(115,p 0xfbe7b1664b524baa99e39482c518828c2),(137,p 0xfb663165cb524aa679a294824418820c2),(46,p 0x3e63185cb5249a279a294824418820c2),(621,p 0xd6b4318c)] ?_
  decide +kernel

theorem step1982 : Forces 16 158 10 [1,6,0,0,9,0,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(20,p 0xfbe7b167cf524caea92628f3c618830c2),(162,p 0xfbe7b166cc524bae992628f34518828c2),(446,p 0xfbe7b166cc524baa990628f34518828c2),(161,p 0xfbe7b1664c524baa990628f34518828c2),(102,p 0xfbe7b1664c524baa990628d2c518828c2),(344,p 0x3e63185ca52499e78c62891c318818c2),(101,p 0x1ad68739c18c6)] ?_
  decide +kernel

theorem step5172 : Forces 16 158 11 [1,6,0,0,0,9,0,0,4,0,8,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524bae51cc4cf34618830c2),(4,p 0xfbe7b166cc524baa49cc44f34518828c2),(4,p 0xfbe63165cb524aa641cc3cb24418820c2),(2,p 0x3e6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step10692 : Forces 16 158 12 [1,6,10,0,0,9,0,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e62678c41862083102),(4,p 0x7df3d8b3662925d524e62278c41852082902),(4,p 0x7df318b2e5a9255320e61e58841842082102),(2,p 0x1f318c14a5111ce7162108)] ?_
  decide +kernel

theorem step10693 : Forces 16 158 12 [1,6,10,11,0,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x3ef9ec59b31492ea9473111ca40c51862883142),(454,p 0xfbe7b1664b524ba649cc3c62903146),(455,p 0x1f64c62cb96a493447398314a)] ?_
  decide +kernel

theorem step10694 : Forces 16 158 12 [1,6,10,0,11,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10004 [(213,p 0x3ef9ec59f3d4932b94730939478e41862083102),(106,p 0x3ef9ec59b31492ea92730939478c41862083102),(319,p 0x3ef9ec59931492ea92730939478c41862083102),(107,p 0x3ef9ec59931492ea92730839478c41852082902),(319,p 0x1f64c62ca94a4933c73982108),(319,p 0x3e631854a52499e39cc)] ?_
  decide +kernel

theorem step16719 : Forces 16 158 13 [1,6,10,0,0,9,11,0,4,0,8,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step16720 : Forces 16 158 13 [1,6,10,12,0,9,11,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cc98a497290712830f1ca40c51852882942),(1,p 0x1f6cc62cb96a49325071a2948)] ?_
  decide +kernel

theorem step16721 : Forces 16 158 13 [1,6,10,0,12,9,11,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(215,p 0x1f7cf62cf9ea4992d0714830941478e41872083902),(323,p 0x1f7cf62cc98a497290712830941478c41852082902),(215,p 0x1f7cf62cc98a497290712830841478c41852082902),(322,p 0x1f64c62ca94a4894202108),(323,p 0x7cc630a94a4894202108)] ?_
  decide +kernel

theorem step16722 : Forces 16 158 13 [1,6,10,0,0,9,11,12,4,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step16723 : Forces 16 158 13 [1,6,10,0,0,9,11,0,4,12,8,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step16724 : Forces 16 158 13 [1,6,10,0,0,9,11,0,4,0,8,12,0,3,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step16725 : Forces 16 158 13 [1,6,10,0,0,9,11,0,4,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step10695 : Forces 16 158 12 [1,6,10,0,0,9,11,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step16719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16720⟩, step16721⟩, True.intro⟩, True.intro⟩, step16722⟩, True.intro⟩, step16723⟩, True.intro⟩, step16724⟩, step16725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10696 : Forces 16 158 12 [1,6,10,0,0,9,0,11,4,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(702,p 0x3ef9ec599314916a41524e62268c41852082902),(175,p 0x3ef9ec599314916a41524e61e68c41852082902),(176,p 0x3ef98c5972d4916a41324e61e58841842082102),(351,p 0x7cc630b94a4911ce61a2108)] ?_
  decide +kernel

theorem step10697 : Forces 16 158 12 [1,6,10,0,0,9,0,0,4,11,8,0,0,3,2] [] Required := by
  refine priced 10003 [(115,p 0x3ef9ec58f6287b126572ce62678e41862083102),(460,p 0x3ef9ec58f62863125d728e62678c41862083102),(230,p 0xfbe631655320e61e58841842082102),(459,p 0x3ec98c5933c73986922106)] ?_
  decide +kernel

theorem step10698 : Forces 16 158 12 [1,6,10,0,0,9,0,0,4,0,8,11,0,3,2] [] Required := by
  refine priced 10000 [(75,p 0x3e7b583dab3e7a9265728e62678c41862083102),(104,p 0x3e7b583dab3662925d524e62678c41852082902),(568,p 0x3e7b583dab3662925d524e62278c41852082902),(105,p 0x3e7b583dab3262925d524e62268a41842082102),(45,p 0x3e7b583dab32629255320e61e58841842082102),(134,p 0x1f3dac2e5a9255320e61e58841842082102)] ?_
  decide +kernel

theorem step10699 : Forces 16 158 12 [1,6,10,0,0,9,0,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step5173 : Forces 16 158 11 [1,6,10,0,0,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step10692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10693⟩, step10694⟩, True.intro⟩, step10695⟩, step10696⟩, True.intro⟩, step10697⟩, True.intro⟩, step10698⟩, step10699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5174 : Forces 16 158 11 [1,6,0,10,0,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(213,p 0x7df3d8b3e7a926572ce62649483c718838c2),(425,p 0x7df3d8b3262925d524e61e394834518828c2),(426,p 0x7df318b2e5a9255320e61a314824418820c2)] ?_
  decide +kernel

theorem step5175 : Forces 16 158 11 [1,6,0,0,10,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 164 [(8,p 0x7df3d8b3e62925d728e612728f34618830c2),(1,p 0x7df3d8b3662925d524e612728f34618830c2),(1,p 0x7df3d8b3662925d524e610728f34518828c2),(1,p 0x7df3d8b3262925d524e610728f34518828c2),(3,p 0x7df3d8b2e5a9255324e60e728d2c418820c2),(4,p 0xf98c61529492678e73091c318818c2)] ?_
  decide +kernel

theorem step10700 : Forces 16 158 12 [1,6,0,0,0,9,10,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x7df3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x7df318b2e5a9254941c420c3cb24418820c2),(2,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step16726 : Forces 16 158 13 [1,6,11,0,0,9,10,0,4,0,8,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step16727 : Forces 16 158 13 [1,6,11,12,0,9,10,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cc98a497290712830f1ca40c51852882942),(1,p 0x1f6cc62cb96a49325071a2948)] ?_
  decide +kernel

theorem step16728 : Forces 16 158 13 [1,6,11,0,12,9,10,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(215,p 0x1f7cf62cf9ea4992d0714830941478e41872083902),(323,p 0x1f7cf62cc98a497290712830941478c41852082902),(215,p 0x1f7cf62cc98a497290712830841478c41852082902),(322,p 0x1f64c62ca94a4894202108),(323,p 0x7cc630a94a4894202108)] ?_
  decide +kernel

theorem step16729 : Forces 16 158 13 [1,6,11,0,0,9,10,12,4,0,8,0,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x1f7cf62cf98a48b5205a8e29462678c41862083102),(1,p 0xfbe7b166cc5245a9029472278c41852082902),(2,p 0x7df318b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step16730 : Forces 16 158 13 [1,6,11,0,0,9,10,0,4,12,8,0,0,3,2] [] Required := by
  refine priced 9999 [(219,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(327,p 0x1f7cf62c7b1431892e5a0e29062678c41862083102),(328,p 0x7df318b2a4a0e21061e58841842082102),(110,p 0x3ec98c59321071a48841842082102),(164,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step16731 : Forces 16 158 13 [1,6,11,0,0,9,10,0,4,0,8,12,0,3,2] [] Required := by
  refine priced 10005 [(101,p 0x1f3dac1ed59f3d4932620e2d062a88e41872083902),(125,p 0x1f3dac1ed59b31492e520e25062678c41852082902),(327,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(125,p 0x1f3dac1ed59931492e520e25062268a41852082902),(277,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102),(50,p 0x1f3dac1ad5992d492a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step16732 : Forces 16 158 13 [1,6,11,0,0,9,10,0,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 12 15 17 ?_
  decide +kernel

theorem step10701 : Forces 16 158 12 [1,6,11,0,0,9,10,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step16726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16727⟩, step16728⟩, True.intro⟩, True.intro⟩, step16729⟩, True.intro⟩, step16730⟩, True.intro⟩, step16731⟩, step16732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10702 : Forces 16 158 12 [1,6,0,11,0,9,10,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(208,p 0x3ef9ec59f3949325a0e2d062641483c718838c2),(417,p 0x3ef9ec59931492e520e25061e39482c518828c2),(208,p 0x3ef9ec5992d492e520e25061e39482c518828c2),(209,p 0x3ed98c5972d49264a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step10703 : Forces 16 158 12 [1,6,0,0,11,9,10,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(206,p 0x3ef9ec59f3d49325a0e2d061482913c718838c2),(309,p 0x3ef9ec59b31492e520e250612828f34518828c2),(310,p 0x3ef9ec59931492e520e250610828f2c518828c2),(1031,p 0xd6b418c6)] ?_
  decide +kernel

theorem step10704 : Forces 16 158 12 [1,6,0,0,0,9,10,11,4,0,8,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f314916a40b51c528c4cf34618830c2),(4,p 0x1f7cf62cd98a48b520528e44f34518828c2),(4,p 0xfbe63165cb52452903cb24418820c2),(2,p 0x7cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step10705 : Forces 16 158 12 [1,6,0,0,0,9,10,0,4,11,8,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step10706 : Forces 16 158 12 [1,6,0,0,0,9,10,0,4,0,8,11,0,3,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step16733 : Forces 16 158 13 [1,6,0,0,0,9,10,0,4,0,8,0,11,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step16734 : Forces 16 158 13 [1,6,12,0,0,9,10,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step16735 : Forces 16 158 13 [1,6,0,12,0,9,10,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 9999 [(156,p 0xf9ec59f3d49325a0e2d062649483c718838c2),(625,p 0xf9ec59931492e520e25061e39482c518828c2),(156,p 0xf98c5972d492a4a0e25061e31482c418820c2),(157,p 0x64c62cb96a49325071a294824418820c2)] ?_
  decide +kernel

theorem step16736 : Forces 16 158 13 [1,6,0,0,12,9,10,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10002 [(33,p 0xf9ec59f3d49325a0e2d061482933c718838c2),(268,p 0xf9ec59f3d492e5a0e290612828f3c618830c2),(502,p 0xf9ec59931492e520e250612828f34518828c2),(133,p 0x631854a52499083891c318818c2)] ?_
  decide +kernel

theorem step16737 : Forces 16 158 13 [1,6,0,0,0,9,10,12,4,0,8,0,11,3,2] [] Required := by
  refine collision 7 9 12 15 16 ?_
  decide +kernel

theorem step16738 : Forces 16 158 13 [1,6,0,0,0,9,10,0,4,12,8,0,11,3,2] [] Required := by
  refine collision 8 10 12 15 16 ?_
  decide +kernel

theorem step16739 : Forces 16 158 13 [1,6,0,0,0,9,10,0,4,0,8,12,11,3,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step10707 : Forces 16 158 12 [1,6,0,0,0,9,10,0,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step16733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16734⟩, step16735⟩, step16736⟩, True.intro⟩, True.intro⟩, step16737⟩, True.intro⟩, step16738⟩, True.intro⟩, step16739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5176 : Forces 16 158 11 [1,6,0,0,0,9,10,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step10700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10701⟩, step10702⟩, step10703⟩, True.intro⟩, True.intro⟩, step10704⟩, True.intro⟩, step10705⟩, True.intro⟩, step10706⟩, step10707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5177 : Forces 16 158 11 [1,6,0,0,0,9,0,10,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(151,p 0x7df3d8b3e729231482e59cc4cf34618830c2),(18,p 0x7df3d8b3e6a9231482e51cc4cf34618830c2),(301,p 0x7df3d8b3262922d482e51cc4cf34618830c2),(207,p 0x7df3d8b3262922d482a49cc3cd34518828c2),(264,p 0x7df3d8b2e5a922d482649cc3cd24418820c2),(122,p 0xf98c60a52839ce2c91c318818c2),(113,p 0x1ed68a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step5178 : Forces 16 158 11 [1,6,0,0,0,9,0,0,4,10,8,0,0,3,2] [] Required := by
  refine priced 10004 [(244,p 0x7df3d8b1ec50e624bae51cc4cf34618830c2),(488,p 0x7df3d8b18c50c624baa49cc44f34518828c2),(244,p 0x1f7cc62caa641cc3cb24418820c2),(244,p 0x7cc63099e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step5179 : Forces 16 158 11 [1,6,0,0,0,9,0,0,4,0,8,10,0,3,2] [] Required := by
  refine priced 10002 [(17,p 0x7cf6b07b567cf524cae51cc4cf34518828c2),(18,p 0x7cf6b07b567cf524baa49cc44f34518828c2),(768,p 0x7cf6b07b566cc524baa49cc44f34518828c2),(17,p 0x7cf6b07b566cc524baa49cc44d2c418820c2),(157,p 0x7cf6b07b5664c524baa49cc44d24418820c2),(18,p 0x7cf6b07b5664c524baa49cc3cd24418820c2)] ?_
  decide +kernel

theorem step10708 : Forces 16 158 12 [1,6,0,0,0,9,0,0,4,0,8,0,10,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step10709 : Forces 16 158 12 [1,6,11,0,0,9,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10001 [(581,p 0x1f3d8b3262925d524e61e78c41852082902),(233,p 0x1f3d8b3262925d324e61e68a41842082102),(116,p 0x1f398b2e5a9255324e61e68a41842082102),(117,p 0xc630b96a4933c73986922106),(930,p 0x318c2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step10710 : Forces 16 158 12 [1,6,0,11,0,9,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 9998 [(101,p 0x1f3d8b3e7a926572ce62649483c618830c2),(67,p 0x1f3d8b3e7a926572ce62641483c618830c2),(472,p 0x1f3d8b3262925d524e61e394834518828c2),(471,p 0x1f318b2e5a9255320e61e314824418820c2),(67,p 0xc630b94a4933c7398314a24318818c2)] ?_
  decide +kernel

theorem step10711 : Forces 16 158 12 [1,6,0,0,11,9,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10002 [(103,p 0x1f3d8b3e7a925d728e612728f3c618830c2),(103,p 0x1f3d8b3e62925d728e612728f34618830c2),(206,p 0x1f3d8b3662925d524e612728f34518828c2),(207,p 0x1f3d8b3662925d524e610728f34518828c2),(206,p 0x1f3d8b3262925d524e610728f34518828c2),(412,p 0x18c61529492678e73091c318818c2)] ?_
  decide +kernel

theorem step16740 : Forces 16 158 13 [1,6,0,0,0,9,11,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step16741 : Forces 16 158 13 [1,6,12,0,0,9,11,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(135,p 0xf9ec59f3d492e5a0e2d062678e41862083102),(338,p 0xf9ec59931492e520e25061e78c41852082902),(473,p 0xf9ec5972d492a4a0e25061e68a41842082102),(676,p 0x318c2a529225081a2108),(405,p 0x2a52922108162108)] ?_
  decide +kernel

theorem step16742 : Forces 16 158 13 [1,6,0,12,0,9,11,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10001 [(130,p 0xf9ec59f3d49325a0e2d062649483c718838c2),(65,p 0xf9ec59f3d49325a0e2d062641483c718838c2),(454,p 0xf9ec59931492e520e25061e394834518828c2),(325,p 0xf9ac5972d492a4a0e25061e314824418820c2),(195,p 0xc630b94a489420294a1c318818c2)] ?_
  decide +kernel

theorem step16743 : Forces 16 158 13 [1,6,0,0,12,9,11,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10002 [(33,p 0xf9ec59f3d49325a0e2d061482933c718838c2),(268,p 0xf9ec59f3d492e5a0e290612828f3c618830c2),(502,p 0xf9ec59931492e520e250612828f34518828c2),(133,p 0x631854a52499083891c318818c2)] ?_
  decide +kernel

theorem step16744 : Forces 16 158 13 [1,6,0,0,0,9,11,12,4,0,8,0,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x3e7b165cb52452903cd24418820c2),(2,p 0xa52859218c6),(1,p 0xa528294a)] ?_
  decide +kernel

theorem step16745 : Forces 16 158 13 [1,6,0,0,0,9,11,0,4,12,8,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step16746 : Forces 16 158 13 [1,6,0,0,0,9,11,0,4,0,8,12,10,3,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step10712 : Forces 16 158 12 [1,6,0,0,0,9,11,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step16740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16741⟩, step16742⟩, step16743⟩, True.intro⟩, True.intro⟩, step16744⟩, True.intro⟩, step16745⟩, True.intro⟩, step16746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10713 : Forces 16 158 12 [1,6,0,0,0,9,0,11,4,0,8,0,10,3,2] [] Required := by
  refine collision 7 9 12 15 15 ?_
  decide +kernel

theorem step10714 : Forces 16 158 12 [1,6,0,0,0,9,0,0,4,11,8,0,10,3,2] [] Required := by
  refine collision 8 10 12 15 15 ?_
  decide +kernel

theorem step10715 : Forces 16 158 12 [1,6,0,0,0,9,0,0,4,0,8,11,10,3,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step5180 : Forces 16 158 11 [1,6,0,0,0,9,0,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step10708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10709⟩, step10710⟩, step10711⟩, True.intro⟩, step10712⟩, step10713⟩, True.intro⟩, step10714⟩, True.intro⟩, step10715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1983 : Forces 16 158 10 [1,6,0,0,0,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step5172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5173⟩, step5174⟩, step5175⟩, True.intro⟩, step5176⟩, step5177⟩, True.intro⟩, step5178⟩, True.intro⟩, step5179⟩, step5180⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
