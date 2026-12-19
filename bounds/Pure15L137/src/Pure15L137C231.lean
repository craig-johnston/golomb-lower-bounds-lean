import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6442 : Forces 15 137 11 [1,3,0,0,8,0,0,0,9,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa990628f34518828c2),(2,p 0x3a73165cb524aa688e628d24418820c2),(2,p 0x731854a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step15055 : Forces 15 137 12 [1,3,10,0,8,0,0,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d54c831478c41852082902),(2,p 0x1d398b2e5a9255344731468841842082102),(2,p 0x398c2a52924d13c63142108)] ?_
  decide +kernel

theorem step15056 : Forces 15 137 12 [1,3,10,11,8,0,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa99062873103186),(2,p 0x1d398b2e5a925534473143188),(2,p 0x1cc61529492689e318a)] ?_
  decide +kernel

theorem step15057 : Forces 15 137 12 [1,3,10,0,8,11,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xe9cc59d39492ea92730939478c41862083102),(769,p 0x318c2239ce),(770,p 0x2239ce)] ?_
  decide +kernel

theorem step26748 : Forces 15 137 13 [1,3,10,0,8,0,11,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step26749 : Forces 15 137 13 [1,3,10,12,8,0,11,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step26750 : Forces 15 137 13 [1,3,10,0,8,12,11,0,9,0,6,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x74e62ce9ca4972d0712830941478c41862083102),(555,p 0x1d398b2e5a924c941c58841842082102),(1111,p 0x4210)] ?_
  decide +kernel

theorem step26751 : Forces 15 137 13 [1,3,10,0,8,0,11,12,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(781,p 0x74e62ce96a48b520528e4c831468a41852082902),(157,p 0x3a731664b524529044831468a41852082902),(312,p 0x1d398b2e5a9244731458841842082102),(1094,p 0x318c)] ?_
  decide +kernel

theorem step26752 : Forces 15 137 13 [1,3,10,0,8,0,11,0,9,12,6,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step26753 : Forces 15 137 13 [1,3,10,0,8,0,11,0,9,0,6,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step15058 : Forces 15 137 12 [1,3,10,0,8,0,11,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26749⟩, True.intro⟩, step26750⟩, True.intro⟩, step26751⟩, True.intro⟩, step26752⟩, True.intro⟩, step26753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15059 : Forces 15 137 12 [1,3,10,0,8,0,0,11,9,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc59d2d4916a4134c831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step15060 : Forces 15 137 12 [1,3,10,0,8,0,0,0,9,11,6,0,5,2] [] Required := by
  refine priced 9999 [(467,p 0xe9cc58e628731265754931478c41862083102),(94,p 0xe9cc58e62873125d54c831478c41852082902),(187,p 0xe9cc58e62863125d54c831478c41852082902),(93,p 0xe9cc58e62863125d344731468a41852082902)] ?_
  decide +kernel

theorem step15061 : Forces 15 137 12 [1,3,10,0,8,0,0,0,9,0,6,11,5,2] [] Required := by
  refine priced 10003 [(37,p 0x3a62925d54c831478c41862083102),(593,p 0x3a62925d54c831478c41852082902),(36,p 0x3a62925d54c831468c41852082902),(13,p 0x365a925d54c831468c41852082902),(73,p 0x2e5a9255344731468a41842082102),(131,p 0x2e5a9255344731468841842082102),(74,p 0x2e5a924d344731458841842082102),(122,p 0x2e52924d13c631448841842082102),(352,p 0x2a52924d13c63142108),(24,p 0xa52899e318c),(148,p 0xa52889e318c)] ?_
  decide +kernel

theorem step6443 : Forces 15 137 11 [1,3,10,0,8,0,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15056⟩, True.intro⟩, step15057⟩, step15058⟩, step15059⟩, True.intro⟩, step15060⟩, True.intro⟩, step15061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6444 : Forces 15 137 11 [1,3,0,10,8,0,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b3662925d34c831439882c518828c2)] ?_
  decide +kernel

theorem step15062 : Forces 15 137 12 [1,3,0,0,8,10,0,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step26754 : Forces 15 137 13 [1,3,11,0,8,10,0,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step26755 : Forces 15 137 13 [1,3,11,12,8,10,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step34102 : Forces 15 137 14 [1,3,11,0,8,10,12,0,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34103 : Forces 15 137 14 [1,3,11,13,8,10,12,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step34104 : Forces 15 137 14 [1,3,11,0,8,10,12,13,9,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step34105 : Forces 15 137 14 [1,3,11,0,8,10,12,0,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step34106 : Forces 15 137 14 [1,3,11,0,8,10,12,0,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26756 : Forces 15 137 13 [1,3,11,0,8,10,12,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34104⟩, True.intro⟩, step34105⟩, True.intro⟩, step34106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34107 : Forces 15 137 14 [1,3,11,0,8,10,0,12,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34108 : Forces 15 137 14 [1,3,11,13,8,10,0,12,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step41826 : Forces 15 137 17 [1,3,11,0,8,10,13,12,9,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41827 : Forces 15 137 17 [1,3,11,16,8,10,13,12,9,0,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 34 ?_
  decide +kernel

theorem step41828 : Forces 15 137 17 [1,3,11,0,8,10,13,12,9,16,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step41829 : Forces 15 137 17 [1,3,11,0,8,10,13,12,9,0,6,16,5,2] [] Required := by
  refine collision 5 7 11 14 23 ?_
  decide +kernel

theorem step40148 : Forces 15 137 16 [1,3,11,0,8,10,13,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41828⟩, True.intro⟩, step41829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38061 : Forces 15 137 15 [1,3,11,0,8,10,13,12,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40148
  decide +kernel

theorem step34109 : Forces 15 137 14 [1,3,11,0,8,10,13,12,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38061
  decide +kernel

theorem step34110 : Forces 15 137 14 [1,3,11,0,8,10,0,12,9,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34111 : Forces 15 137 14 [1,3,11,0,8,10,0,12,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26757 : Forces 15 137 13 [1,3,11,0,8,10,0,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34108⟩, True.intro⟩, True.intro⟩, step34109⟩, True.intro⟩, True.intro⟩, step34110⟩, True.intro⟩, step34111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26758 : Forces 15 137 13 [1,3,11,0,8,10,0,0,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26759 : Forces 15 137 13 [1,3,11,0,8,10,0,0,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step15063 : Forces 15 137 12 [1,3,11,0,8,10,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26755⟩, True.intro⟩, True.intro⟩, step26756⟩, step26757⟩, True.intro⟩, step26758⟩, True.intro⟩, step26759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15064 : Forces 15 137 12 [1,3,0,11,8,10,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492ea92730839439c834518828c2),(1,p 0x74e62cb96a4954c839839ca24418820c2)] ?_
  decide +kernel

theorem step26760 : Forces 15 137 13 [1,3,0,0,8,10,11,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34112 : Forces 15 137 14 [1,3,12,0,8,10,11,0,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34113 : Forces 15 137 14 [1,3,12,13,8,10,11,0,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step38062 : Forces 15 137 15 [1,3,12,0,8,10,11,13,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38063 : Forces 15 137 15 [1,3,12,14,8,10,11,13,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step38064 : Forces 15 137 15 [1,3,12,0,8,10,11,13,9,14,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step38065 : Forces 15 137 15 [1,3,12,0,8,10,11,13,9,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step34114 : Forces 15 137 14 [1,3,12,0,8,10,11,13,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38064⟩, True.intro⟩, step38065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34115 : Forces 15 137 14 [1,3,12,0,8,10,11,0,9,13,6,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step34116 : Forces 15 137 14 [1,3,12,0,8,10,11,0,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26761 : Forces 15 137 13 [1,3,12,0,8,10,11,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34114⟩, True.intro⟩, step34115⟩, True.intro⟩, step34116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26762 : Forces 15 137 13 [1,3,0,12,8,10,11,0,9,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step26763 : Forces 15 137 13 [1,3,0,0,8,10,11,12,9,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step26764 : Forces 15 137 13 [1,3,0,0,8,10,11,0,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26765 : Forces 15 137 13 [1,3,0,0,8,10,11,0,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step15065 : Forces 15 137 12 [1,3,0,0,8,10,11,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26761⟩, step26762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26763⟩, True.intro⟩, step26764⟩, True.intro⟩, step26765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26766 : Forces 15 137 13 [1,3,0,0,8,10,0,11,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34117 : Forces 15 137 14 [1,3,12,0,8,10,0,11,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34118 : Forces 15 137 14 [1,3,12,13,8,10,0,11,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step38066 : Forces 15 137 15 [1,3,12,0,8,10,13,11,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38067 : Forces 15 137 15 [1,3,12,14,8,10,13,11,9,0,6,0,5,2] [] Required := by
  refine collision 2 5 5 8 34 ?_
  decide +kernel

theorem step38068 : Forces 15 137 15 [1,3,12,0,8,10,13,11,9,14,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step38069 : Forces 15 137 15 [1,3,12,0,8,10,13,11,9,0,6,14,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step34119 : Forces 15 137 14 [1,3,12,0,8,10,13,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38068⟩, True.intro⟩, step38069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34120 : Forces 15 137 14 [1,3,12,0,8,10,0,11,9,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34121 : Forces 15 137 14 [1,3,12,0,8,10,0,11,9,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step26767 : Forces 15 137 13 [1,3,12,0,8,10,0,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34118⟩, True.intro⟩, True.intro⟩, step34119⟩, True.intro⟩, True.intro⟩, step34120⟩, True.intro⟩, step34121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26768 : Forces 15 137 13 [1,3,0,12,8,10,0,11,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step34122 : Forces 15 137 14 [1,3,0,0,8,10,12,11,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38070 : Forces 15 137 15 [1,3,13,0,8,10,12,11,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38071 : Forces 15 137 15 [1,3,13,14,8,10,12,11,9,0,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step38072 : Forces 15 137 15 [1,3,13,0,8,10,12,11,9,14,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step38073 : Forces 15 137 15 [1,3,13,0,8,10,12,11,9,0,6,14,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step34123 : Forces 15 137 14 [1,3,13,0,8,10,12,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38072⟩, True.intro⟩, step38073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34124 : Forces 15 137 14 [1,3,0,13,8,10,12,11,9,0,6,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step34125 : Forces 15 137 14 [1,3,0,0,8,10,12,11,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step34126 : Forces 15 137 14 [1,3,0,0,8,10,12,11,9,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step26769 : Forces 15 137 13 [1,3,0,0,8,10,12,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34123⟩, step34124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34125⟩, True.intro⟩, step34126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26770 : Forces 15 137 13 [1,3,0,0,8,10,0,11,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26771 : Forces 15 137 13 [1,3,0,0,8,10,0,11,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step15066 : Forces 15 137 12 [1,3,0,0,8,10,0,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26767⟩, step26768⟩, True.intro⟩, True.intro⟩, step26769⟩, True.intro⟩, True.intro⟩, step26770⟩, True.intro⟩, step26771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15067 : Forces 15 137 12 [1,3,0,0,8,10,0,0,9,11,6,0,5,2] [] Required := by
  refine priced 9999 [(467,p 0xe9cc58e628731265728e612728f34618830c2),(94,p 0xe9cc58e62873125d524e610728f34518828c2),(187,p 0xe9cc58e62863125d524e610728f34518828c2),(93,p 0xe9cc58e62863125d320e60e728d2c518828c2)] ?_
  decide +kernel

theorem step15068 : Forces 15 137 12 [1,3,0,0,8,10,0,0,9,0,6,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step6445 : Forces 15 137 11 [1,3,0,0,8,10,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15063⟩, step15064⟩, True.intro⟩, True.intro⟩, step15065⟩, step15066⟩, True.intro⟩, step15067⟩, True.intro⟩, step15068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15069 : Forces 15 137 12 [1,3,0,0,8,0,10,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step26772 : Forces 15 137 13 [1,3,11,0,8,0,10,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step26773 : Forces 15 137 13 [1,3,11,12,8,0,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step34127 : Forces 15 137 14 [1,3,11,0,8,12,10,0,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34128 : Forces 15 137 14 [1,3,11,13,8,12,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step34129 : Forces 15 137 14 [1,3,11,0,8,12,10,13,9,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step34130 : Forces 15 137 14 [1,3,11,0,8,12,10,0,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step34131 : Forces 15 137 14 [1,3,11,0,8,12,10,0,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step26774 : Forces 15 137 13 [1,3,11,0,8,12,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34129⟩, True.intro⟩, step34130⟩, True.intro⟩, step34131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34132 : Forces 15 137 14 [1,3,11,0,8,0,10,12,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34133 : Forces 15 137 14 [1,3,11,13,8,0,10,12,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step34134 : Forces 15 137 14 [1,3,11,0,8,13,10,12,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step34135 : Forces 15 137 14 [1,3,11,0,8,0,10,12,9,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step34136 : Forces 15 137 14 [1,3,11,0,8,0,10,12,9,0,6,13,5,2] [] Required := by
  refine priced 9999 [(256,p 0x64b524529044831468a41852082902),(1026,p 0x64b524529044731458a41842082102),(769,p 0x2e52923c73142908)] ?_
  decide +kernel

theorem step26775 : Forces 15 137 13 [1,3,11,0,8,0,10,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34133⟩, True.intro⟩, step34134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34135⟩, True.intro⟩, step34136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26776 : Forces 15 137 13 [1,3,11,0,8,0,10,0,9,12,6,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step26777 : Forces 15 137 13 [1,3,11,0,8,0,10,0,9,0,6,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step15070 : Forces 15 137 12 [1,3,11,0,8,0,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26773⟩, True.intro⟩, step26774⟩, True.intro⟩, step26775⟩, True.intro⟩, step26776⟩, True.intro⟩, step26777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15071 : Forces 15 137 12 [1,3,0,11,8,0,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e4c8314398834518828c2),(1,p 0xe9cc5972d492a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step26778 : Forces 15 137 13 [1,3,0,0,8,11,10,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34137 : Forces 15 137 14 [1,3,12,0,8,11,10,0,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34138 : Forces 15 137 14 [1,3,12,13,8,11,10,0,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step38074 : Forces 15 137 15 [1,3,12,0,8,11,10,13,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38075 : Forces 15 137 15 [1,3,12,14,8,11,10,13,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step38076 : Forces 15 137 15 [1,3,12,0,8,11,10,13,9,14,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step38077 : Forces 15 137 15 [1,3,12,0,8,11,10,13,9,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step34139 : Forces 15 137 14 [1,3,12,0,8,11,10,13,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38076⟩, True.intro⟩, step38077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34140 : Forces 15 137 14 [1,3,12,0,8,11,10,0,9,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34141 : Forces 15 137 14 [1,3,12,0,8,11,10,0,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step26779 : Forces 15 137 13 [1,3,12,0,8,11,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34139⟩, True.intro⟩, step34140⟩, True.intro⟩, step34141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26780 : Forces 15 137 13 [1,3,0,12,8,11,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step26781 : Forces 15 137 13 [1,3,0,0,8,11,10,12,9,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step26782 : Forces 15 137 13 [1,3,0,0,8,11,10,0,9,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step26783 : Forces 15 137 13 [1,3,0,0,8,11,10,0,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15072 : Forces 15 137 12 [1,3,0,0,8,11,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26779⟩, step26780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26781⟩, True.intro⟩, step26782⟩, True.intro⟩, step26783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26784 : Forces 15 137 13 [1,3,0,0,8,0,10,11,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step34142 : Forces 15 137 14 [1,3,12,0,8,0,10,11,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34143 : Forces 15 137 14 [1,3,12,13,8,0,10,11,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step34144 : Forces 15 137 14 [1,3,12,0,8,13,10,11,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step34145 : Forces 15 137 14 [1,3,12,0,8,0,10,11,9,13,6,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step34146 : Forces 15 137 14 [1,3,12,0,8,0,10,11,9,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step26785 : Forces 15 137 13 [1,3,12,0,8,0,10,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34143⟩, True.intro⟩, step34144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34145⟩, True.intro⟩, step34146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26786 : Forces 15 137 13 [1,3,0,12,8,0,10,11,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step26787 : Forces 15 137 13 [1,3,0,0,8,12,10,11,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step26788 : Forces 15 137 13 [1,3,0,0,8,0,10,11,9,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step26789 : Forces 15 137 13 [1,3,0,0,8,0,10,11,9,0,6,12,5,2] [] Required := by
  refine priced 10000 [(526,p 0x1d314916a40a51c992628f2c518828c2),(527,p 0xb96a48a52088e628d24418820c2),(526,p 0x5ca52478c628b24318818c2)] ?_
  decide +kernel

theorem step15073 : Forces 15 137 12 [1,3,0,0,8,0,10,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26785⟩, step26786⟩, True.intro⟩, step26787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26788⟩, True.intro⟩, step26789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15074 : Forces 15 137 12 [1,3,0,0,8,0,10,0,9,11,6,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(2,p 0xe9cc58e62863125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step15075 : Forces 15 137 12 [1,3,0,0,8,0,10,0,9,0,6,11,5,2] [] Required := by
  refine priced 10003 [(217,p 0x3a62925ca41c990628f34518828c2),(435,p 0x3a629254941c990628f2c518828c2),(218,p 0x3a5a9254941c88e628d2c518828c2),(652,p 0x2e52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step6446 : Forces 15 137 11 [1,3,0,0,8,0,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15070⟩, step15071⟩, True.intro⟩, step15072⟩, True.intro⟩, step15073⟩, True.intro⟩, step15074⟩, True.intro⟩, step15075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15076 : Forces 15 137 12 [1,3,0,0,8,0,0,10,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step26790 : Forces 15 137 13 [1,3,11,0,8,0,0,10,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step26791 : Forces 15 137 13 [1,3,11,12,8,0,0,10,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step34147 : Forces 15 137 14 [1,3,11,0,8,12,0,10,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34148 : Forces 15 137 14 [1,3,11,13,8,12,0,10,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41830 : Forces 15 137 17 [1,3,11,0,8,12,13,10,9,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41831 : Forces 15 137 17 [1,3,11,16,8,12,13,10,9,0,6,0,5,2] [] Required := by
  refine collision 2 5 5 8 35 ?_
  decide +kernel

theorem step41832 : Forces 15 137 17 [1,3,11,0,8,12,13,10,9,16,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step41833 : Forces 15 137 17 [1,3,11,0,8,12,13,10,9,0,6,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step40149 : Forces 15 137 16 [1,3,11,0,8,12,13,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41832⟩, True.intro⟩, step41833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38078 : Forces 15 137 15 [1,3,11,0,8,12,13,10,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40149
  decide +kernel

theorem step34149 : Forces 15 137 14 [1,3,11,0,8,12,13,10,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38078
  decide +kernel

theorem step34150 : Forces 15 137 14 [1,3,11,0,8,12,0,10,9,13,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step34151 : Forces 15 137 14 [1,3,11,0,8,12,0,10,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step26792 : Forces 15 137 13 [1,3,11,0,8,12,0,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34148⟩, True.intro⟩, True.intro⟩, step34149⟩, True.intro⟩, True.intro⟩, step34150⟩, True.intro⟩, step34151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34152 : Forces 15 137 14 [1,3,11,0,8,0,12,10,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34153 : Forces 15 137 14 [1,3,11,13,8,0,12,10,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step41834 : Forces 15 137 17 [1,3,11,0,8,13,12,10,9,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41835 : Forces 15 137 17 [1,3,11,16,8,13,12,10,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step41836 : Forces 15 137 17 [1,3,11,0,8,13,12,10,9,16,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step41837 : Forces 15 137 17 [1,3,11,0,8,13,12,10,9,0,6,16,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step40150 : Forces 15 137 16 [1,3,11,0,8,13,12,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41836⟩, True.intro⟩, step41837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38079 : Forces 15 137 15 [1,3,11,0,8,13,12,10,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40150
  decide +kernel

theorem step34154 : Forces 15 137 14 [1,3,11,0,8,13,12,10,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38079
  decide +kernel

theorem step34155 : Forces 15 137 14 [1,3,11,0,8,0,12,10,9,13,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step34156 : Forces 15 137 14 [1,3,11,0,8,0,12,10,9,0,6,13,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step26793 : Forces 15 137 13 [1,3,11,0,8,0,12,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34153⟩, True.intro⟩, step34154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34155⟩, True.intro⟩, step34156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26794 : Forces 15 137 13 [1,3,11,0,8,0,0,10,9,12,6,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c7314398918c41754931478c41862083102),(217,p 0x3a7316398a18c4954c831478c41852082902),(218,p 0x3a7316398a18c4954c831468a41852082902)] ?_
  decide +kernel

theorem step26795 : Forces 15 137 13 [1,3,11,0,8,0,0,10,9,0,6,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step15077 : Forces 15 137 12 [1,3,11,0,8,0,0,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26791⟩, True.intro⟩, step26792⟩, step26793⟩, True.intro⟩, True.intro⟩, step26794⟩, True.intro⟩, step26795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15078 : Forces 15 137 12 [1,3,0,11,8,0,0,10,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step15079 : Forces 15 137 12 [1,3,0,0,8,11,0,10,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step26796 : Forces 15 137 13 [1,3,0,0,8,0,11,10,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step34157 : Forces 15 137 14 [1,3,12,0,8,0,11,10,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34158 : Forces 15 137 14 [1,3,12,13,8,0,11,10,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step34159 : Forces 15 137 14 [1,3,12,0,8,13,11,10,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step34160 : Forces 15 137 14 [1,3,12,0,8,0,11,10,9,13,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step34161 : Forces 15 137 14 [1,3,12,0,8,0,11,10,9,0,6,13,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step26797 : Forces 15 137 13 [1,3,12,0,8,0,11,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34158⟩, True.intro⟩, step34159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34160⟩, True.intro⟩, step34161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26798 : Forces 15 137 13 [1,3,0,12,8,0,11,10,9,0,6,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x74e62ce98a48b520528e4c931439882c518828c2),(159,p 0x3a731664b52452904c831439882c518828c2),(238,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step34162 : Forces 15 137 14 [1,3,0,0,8,12,11,10,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38080 : Forces 15 137 15 [1,3,13,0,8,12,11,10,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38081 : Forces 15 137 15 [1,3,13,14,8,12,11,10,9,0,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step38082 : Forces 15 137 15 [1,3,13,0,8,12,11,10,9,14,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step38083 : Forces 15 137 15 [1,3,13,0,8,12,11,10,9,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step34163 : Forces 15 137 14 [1,3,13,0,8,12,11,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38082⟩, True.intro⟩, step38083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34164 : Forces 15 137 14 [1,3,0,13,8,12,11,10,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step34165 : Forces 15 137 14 [1,3,0,0,8,12,11,10,9,13,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step34166 : Forces 15 137 14 [1,3,0,0,8,12,11,10,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step26799 : Forces 15 137 13 [1,3,0,0,8,12,11,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34163⟩, step34164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34165⟩, True.intro⟩, step34166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26800 : Forces 15 137 13 [1,3,0,0,8,0,11,10,9,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step26801 : Forces 15 137 13 [1,3,0,0,8,0,11,10,9,0,6,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step15080 : Forces 15 137 12 [1,3,0,0,8,0,11,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26797⟩, step26798⟩, True.intro⟩, step26799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26800⟩, True.intro⟩, step26801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15081 : Forces 15 137 12 [1,3,0,0,8,0,0,10,9,11,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62c731439892ea92628f34618830c2),(91,p 0x74e62c731431892e992628f34618830c2),(91,p 0x74e62c731431892a990628f34518828c2),(363,p 0x3a7316398a26990628d2c518828c2),(91,p 0x1d398b2688e628d24418820c2),(273,p 0x1d398b2688e628b24418820c2),(91,p 0x1d398b2688e628b24318818c2),(91,p 0x318c)] ?_
  decide +kernel

theorem step15082 : Forces 15 137 12 [1,3,0,0,8,0,0,10,9,0,6,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3a62922d4826990628f2c518828c2),(834,p 0x2d4a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step6447 : Forces 15 137 11 [1,3,0,0,8,0,0,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15077⟩, step15078⟩, True.intro⟩, step15079⟩, step15080⟩, True.intro⟩, True.intro⟩, step15081⟩, True.intro⟩, step15082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6448 : Forces 15 137 11 [1,3,0,0,8,0,0,0,9,10,6,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x1d398b1cc50e624baea92628f34618830c2),(416,p 0x1d398b1cc50e624baa990628f34518828c2)] ?_
  decide +kernel

theorem step6449 : Forces 15 137 11 [1,3,0,0,8,0,0,0,9,0,6,10,5,2] [] Required := by
  refine priced 10002 [(192,p 0x74e524baa992628f34618830c2),(193,p 0x74e524baa990628f2c518828c2),(769,p 0x5cb524aa688e628d24418820c2),(192,p 0x5ca5249a678c628b24318818c2),(192,p 0x5ca5249a278c628b1c318818c2)] ?_
  decide +kernel

theorem step2640 : Forces 15 137 10 [1,3,0,0,8,0,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6443⟩, step6444⟩, True.intro⟩, step6445⟩, step6446⟩, step6447⟩, True.intro⟩, step6448⟩, True.intro⟩, step6449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2641 : Forces 15 137 10 [1,3,0,0,8,0,0,0,0,9,6,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3a7316398a32baa990628f34518828c2),(434,p 0x398c2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step2642 : Forces 15 137 10 [1,3,0,0,8,0,0,0,0,0,6,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xeb2baa990628f34518828c2),(2,p 0xbaeaa688e628d24418820c2),(2,p 0xaaa9a278c62891c318818c2)] ?_
  decide +kernel

theorem step2643 : Forces 15 137 10 [1,3,0,0,0,8,0,0,0,0,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x74e62ceb2baa49cc44f34518828c2),(2,p 0x74e62cbaeaa641cc3cd24418820c2),(2,p 0xe630aaa9a239cc3491c318818c2)] ?_
  decide +kernel

end Pure15L137
