import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9938 : Forces 16 158 12 [1,3,0,0,0,10,0,0,9,0,6,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step9939 : Forces 16 158 12 [1,3,11,0,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step15938 : Forces 16 158 13 [1,3,0,11,0,10,0,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step15939 : Forces 16 158 13 [1,3,12,11,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step15940 : Forces 16 158 13 [1,3,0,11,12,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 68 [(3,p 0xf9ec59f31492eb94730939439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834518828c2),(1,p 0xf9cc5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step21300 : Forces 16 158 15 [1,3,0,11,0,10,12,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step21301 : Forces 16 158 15 [1,3,14,11,0,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a9254941c420c3c62902946),(3,p 0x14a508420294a)] ?_
  decide +kernel

theorem step21302 : Forces 16 158 15 [1,3,0,11,14,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(417,p 0x7cf62cf9aa4972d0714830941442083c618830c2),(208,p 0x3e7b166cc524b948389418420a34618830c2),(208,p 0x3e7b1664b524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25003 : Forces 16 158 17 [1,3,0,11,0,10,12,14,9,0,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step25004 : Forces 16 158 17 [1,3,16,11,0,10,12,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xf9ec5992d4916a40f1ca40a51852882942)] ?_
  decide +kernel

theorem step25005 : Forces 16 158 17 [1,3,0,11,16,10,12,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step25006 : Forces 16 158 17 [1,3,0,11,0,10,12,14,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step25007 : Forces 16 158 17 [1,3,0,11,0,10,12,14,9,0,6,16,8,5,2] [] Required := by
  refine collision 6 9 10 14 35 ?_
  decide +kernel

theorem step23139 : Forces 16 158 16 [1,3,0,11,0,10,12,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25004⟩, True.intro⟩, step25005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25006⟩, True.intro⟩, step25007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21303 : Forces 16 158 15 [1,3,0,11,0,10,12,14,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23139
  decide +kernel

theorem step25008 : Forces 16 158 17 [1,3,0,11,0,10,12,0,9,14,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step25009 : Forces 16 158 17 [1,3,16,11,0,10,12,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step25010 : Forces 16 158 17 [1,3,0,11,16,10,12,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 9997 [(714,p 0x1f3d8b1ec50d624b96838a4184a0a34618830c2),(715,p 0x842018c6),(714,p 0x18c6)] ?_
  decide +kernel

theorem step25916 : Forces 16 158 18 [1,3,0,11,0,10,12,16,9,14,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25917 : Forces 16 158 18 [1,3,17,11,0,10,12,16,9,14,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step25918 : Forces 16 158 18 [1,3,0,11,17,10,12,16,9,14,6,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step25919 : Forces 16 158 18 [1,3,0,11,0,10,12,16,9,14,6,17,8,5,2] [] Required := by
  refine collision 7 9 11 13 25 ?_
  decide +kernel

theorem step25011 : Forces 16 158 17 [1,3,0,11,0,10,12,16,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25917⟩, True.intro⟩, step25918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25012 : Forces 16 158 17 [1,3,0,11,0,10,12,0,9,14,6,16,8,5,2] [] Required := by
  refine collision 8 11 11 14 29 ?_
  decide +kernel

theorem step23140 : Forces 16 158 16 [1,3,0,11,0,10,12,0,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25009⟩, True.intro⟩, step25010⟩, True.intro⟩, True.intro⟩, step25011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21304 : Forces 16 158 15 [1,3,0,11,0,10,12,0,9,14,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23140
  decide +kernel

theorem step21305 : Forces 16 158 15 [1,3,0,11,0,10,12,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step19557 : Forces 16 158 14 [1,3,0,11,0,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21301⟩, True.intro⟩, step21302⟩, True.intro⟩, True.intro⟩, step21303⟩, True.intro⟩, step21304⟩, True.intro⟩, step21305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15941 : Forces 16 158 13 [1,3,0,11,0,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19557
  decide +kernel

theorem step21306 : Forces 16 158 15 [1,3,0,11,0,10,0,12,9,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step21307 : Forces 16 158 15 [1,3,14,11,0,10,0,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a50739c294a)] ?_
  decide +kernel

theorem step21308 : Forces 16 158 15 [1,3,0,11,14,10,0,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 9998 [(278,p 0x7cf62cf9aa48b520b94730939441c834618830c2),(555,p 0x7cf62cd98a48b520a92730939439c834618830c2),(278,p 0x5294)] ?_
  decide +kernel

theorem step25013 : Forces 16 158 17 [1,3,0,11,0,10,14,12,9,0,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step25014 : Forces 16 158 17 [1,3,16,11,0,10,14,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0x3e7b165cb5245a903c62902946),(2,p 0xa528294a)] ?_
  decide +kernel

theorem step25015 : Forces 16 158 17 [1,3,0,11,16,10,14,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step25920 : Forces 16 158 18 [1,3,0,11,0,10,14,12,9,16,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25921 : Forces 16 158 18 [1,3,17,11,0,10,14,12,9,16,6,0,8,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step26128 : Forces 16 158 19 [1,3,0,11,17,10,14,12,9,16,6,0,8,5,2] [18] Required := by
  refine priced 118 [(4,p 0xf9ec58f628631234618830c2),(4,p 0xf9ec58d628631234518828c2),(4,p 0x3e631624418820c2),(2,p 0x63181c318818c2)] ?_
  decide +kernel

theorem step26129 : Forces 16 158 19 [1,3,18,11,17,10,14,12,9,16,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step26130 : Forces 16 158 19 [1,3,0,11,17,10,14,12,9,16,6,18,8,5,2] [] Required := by
  refine collision 8 11 11 14 31 ?_
  decide +kernel

theorem step25922 : Forces 16 158 18 [1,3,0,11,17,10,14,12,9,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25923 : Forces 16 158 18 [1,3,0,11,0,10,14,12,9,16,6,17,8,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step25016 : Forces 16 158 17 [1,3,0,11,0,10,14,12,9,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25921⟩, True.intro⟩, step25922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25017 : Forces 16 158 17 [1,3,0,11,0,10,14,12,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step23141 : Forces 16 158 16 [1,3,0,11,0,10,14,12,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25014⟩, True.intro⟩, step25015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25016⟩, True.intro⟩, step25017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21309 : Forces 16 158 15 [1,3,0,11,0,10,14,12,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23141
  decide +kernel

theorem step21310 : Forces 16 158 15 [1,3,0,11,0,10,0,12,9,14,6,0,8,5,2] [] Required := by
  refine priced 9998 [(227,p 0x7cf62c7b143d8918c4172ce626414834618830c2),(682,p 0x1f3d8b18c51524e61e31482c518828c2),(1136,p 0xe738529418c6)] ?_
  decide +kernel

theorem step21311 : Forces 16 158 15 [1,3,0,11,0,10,0,12,9,0,6,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19558 : Forces 16 158 14 [1,3,0,11,0,10,0,12,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21307⟩, True.intro⟩, step21308⟩, True.intro⟩, step21309⟩, True.intro⟩, True.intro⟩, step21310⟩, True.intro⟩, step21311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15942 : Forces 16 158 13 [1,3,0,11,0,10,0,12,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19558
  decide +kernel

theorem step15943 : Forces 16 158 13 [1,3,0,11,0,10,0,0,9,12,6,0,8,5,2] [] Required := by
  refine priced 10002 [(175,p 0xf9ec58f6286b125d72ce626394834618830c2),(351,p 0xf9ec58f6286b125d72ce622394834618830c2),(176,p 0xf9ec58f62863125d728e622394834618830c2),(175,p 0x3263164d11ce61a294824418820c2),(176,p 0x133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step15944 : Forces 16 158 13 [1,3,0,11,0,10,0,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step9940 : Forces 16 158 12 [1,3,0,11,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15939⟩, True.intro⟩, step15940⟩, True.intro⟩, step15941⟩, step15942⟩, True.intro⟩, step15943⟩, True.intro⟩, step15944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15945 : Forces 16 158 13 [1,3,0,0,11,10,0,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e612728f34618830c2),(4,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x1f318b2e5a9255320e60e728b24418820c2),(2,p 0x18c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step15946 : Forces 16 158 13 [1,3,12,0,11,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step15947 : Forces 16 158 13 [1,3,0,12,11,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 68 [(3,p 0xf9ec59f31492eb94730939439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834518828c2),(1,p 0xf9cc5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step21312 : Forces 16 158 15 [1,3,0,0,11,10,12,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step21313 : Forces 16 158 15 [1,3,14,0,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x7cf62cc96a497250712830841468a41852082902),(2,p 0x318c16a5084202108)] ?_
  decide +kernel

theorem step21314 : Forces 16 158 15 [1,3,0,14,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7cf62cf9ea4972d0714830941442083c718838c2),(209,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(416,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step25018 : Forces 16 158 17 [1,3,0,0,11,10,12,14,9,0,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b167cc5245a902d4714a30f34618830c2),(4,p 0x1f3d8b3662922d4814a38f34518828c2),(4,p 0xf98c5972d4914a40b24418820c2),(2,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step25924 : Forces 16 158 18 [1,3,16,0,11,10,12,14,9,0,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d4816a38a51878c41862083102),(4,p 0xf9ec59b314916a40a51c78c41852082902),(4,p 0x7cc62cb96a48a52058841842082102),(2,p 0x18c60a5282108)] ?_
  decide +kernel

theorem step25925 : Forces 16 158 18 [1,3,16,17,11,10,12,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step25926 : Forces 16 158 18 [1,3,16,0,11,10,12,14,9,17,6,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step25927 : Forces 16 158 18 [1,3,16,0,11,10,12,14,9,0,6,17,8,5,2] [] Required := by
  refine collision 5 8 10 14 36 ?_
  decide +kernel

theorem step25019 : Forces 16 158 17 [1,3,16,0,11,10,12,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25926⟩, True.intro⟩, step25927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25020 : Forces 16 158 17 [1,3,0,16,11,10,12,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9998 [(417,p 0xf9ec59f314916a40b51c528c34618830c2),(416,p 0x7cf62cd98a48b520528e34518828c2)] ?_
  decide +kernel

theorem step25021 : Forces 16 158 17 [1,3,0,0,11,10,12,14,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step25022 : Forces 16 158 17 [1,3,0,0,11,10,12,14,9,0,6,16,8,5,2] [] Required := by
  refine collision 6 9 10 14 35 ?_
  decide +kernel

theorem step23142 : Forces 16 158 16 [1,3,0,0,11,10,12,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25019⟩, step25020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25021⟩, True.intro⟩, step25022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21315 : Forces 16 158 15 [1,3,0,0,11,10,12,14,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23142
  decide +kernel

theorem step21316 : Forces 16 158 15 [1,3,0,0,11,10,12,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 10007 [(556,p 0x7cf62c7b143d89325a0e2d061482913c718838c2),(555,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step21317 : Forces 16 158 15 [1,3,0,0,11,10,12,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step19559 : Forces 16 158 14 [1,3,0,0,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21313⟩, step21314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21315⟩, True.intro⟩, step21316⟩, True.intro⟩, step21317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15948 : Forces 16 158 13 [1,3,0,0,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19559
  decide +kernel

theorem step15949 : Forces 16 158 13 [1,3,0,0,11,10,0,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step15950 : Forces 16 158 13 [1,3,0,0,11,10,0,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step15951 : Forces 16 158 13 [1,3,0,0,11,10,0,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e612728f34618830c2),(4,p 0x3662925d524e610728f34518828c2),(4,p 0x2e5a9255320e60e728b24418820c2),(2,p 0xa52888e73891c318818c2)] ?_
  decide +kernel

theorem step9941 : Forces 16 158 12 [1,3,0,0,11,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15946⟩, step15947⟩, True.intro⟩, True.intro⟩, step15948⟩, step15949⟩, True.intro⟩, step15950⟩, True.intro⟩, step15951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15952 : Forces 16 158 13 [1,3,0,0,0,10,11,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step15953 : Forces 16 158 13 [1,3,12,0,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step21318 : Forces 16 158 15 [1,3,0,12,0,10,11,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step21319 : Forces 16 158 15 [1,3,14,12,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a9254941c420c3c62902946),(3,p 0x14a508420294a)] ?_
  decide +kernel

theorem step21320 : Forces 16 158 15 [1,3,0,12,14,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(417,p 0x7cf62cf9aa4972d0714830941442083c618830c2),(208,p 0x3e7b166cc524b948389418420a34618830c2),(208,p 0x3e7b1664b524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25023 : Forces 16 158 17 [1,3,0,12,0,10,11,14,9,0,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step25928 : Forces 16 158 18 [1,3,16,12,0,10,11,14,9,0,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b167cc5245a902d4714a3131ca40c51862883142),(4,p 0x1f3d8b3662922d4814a3911ca40c51852882942),(4,p 0x1f318b2e5a9229481e2948),(2,p 0x18c60a528294a)] ?_
  decide +kernel

theorem step25929 : Forces 16 158 18 [1,3,16,12,17,10,11,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3e7b1664b5245a90)] ?_
  decide +kernel

theorem step25930 : Forces 16 158 18 [1,3,16,12,0,10,11,14,9,17,6,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step25931 : Forces 16 158 18 [1,3,16,12,0,10,11,14,9,0,6,17,8,5,2] [] Required := by
  refine collision 0 4 11 15 32 ?_
  decide +kernel

theorem step25024 : Forces 16 158 17 [1,3,16,12,0,10,11,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25930⟩, True.intro⟩, step25931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25025 : Forces 16 158 17 [1,3,0,12,16,10,11,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(667,p 0x7cf62cc96a48b520528e2c518828c2),(666,p 0x3e6b165cb524529024418820c2)] ?_
  decide +kernel

theorem step25026 : Forces 16 158 17 [1,3,0,12,0,10,11,14,9,16,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step25027 : Forces 16 158 17 [1,3,0,12,0,10,11,14,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 35 ?_
  decide +kernel

theorem step23143 : Forces 16 158 16 [1,3,0,12,0,10,11,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25024⟩, True.intro⟩, step25025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25026⟩, True.intro⟩, step25027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21321 : Forces 16 158 15 [1,3,0,12,0,10,11,14,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23143
  decide +kernel

theorem step25028 : Forces 16 158 17 [1,3,0,12,0,10,11,0,9,14,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step25029 : Forces 16 158 17 [1,3,16,12,0,10,11,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step25030 : Forces 16 158 17 [1,3,0,12,16,10,11,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 9997 [(714,p 0x1f3d8b1ec50d624b96838a4184a0a34618830c2),(715,p 0x842018c6),(714,p 0x18c6)] ?_
  decide +kernel

theorem step25932 : Forces 16 158 18 [1,3,0,12,0,10,11,16,9,14,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25933 : Forces 16 158 18 [1,3,17,12,0,10,11,16,9,14,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step25934 : Forces 16 158 18 [1,3,0,12,17,10,11,16,9,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 8 11 29 ?_
  decide +kernel

theorem step25935 : Forces 16 158 18 [1,3,0,12,0,10,11,16,9,14,6,17,8,5,2] [] Required := by
  refine collision 7 9 11 13 25 ?_
  decide +kernel

theorem step25031 : Forces 16 158 17 [1,3,0,12,0,10,11,16,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25933⟩, True.intro⟩, step25934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25032 : Forces 16 158 17 [1,3,0,12,0,10,11,0,9,14,6,16,8,5,2] [] Required := by
  refine collision 8 11 11 14 29 ?_
  decide +kernel

theorem step23144 : Forces 16 158 16 [1,3,0,12,0,10,11,0,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25029⟩, True.intro⟩, step25030⟩, True.intro⟩, True.intro⟩, step25031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21322 : Forces 16 158 15 [1,3,0,12,0,10,11,0,9,14,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23144
  decide +kernel

theorem step21323 : Forces 16 158 15 [1,3,0,12,0,10,11,0,9,0,6,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19560 : Forces 16 158 14 [1,3,0,12,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21319⟩, True.intro⟩, step21320⟩, True.intro⟩, True.intro⟩, step21321⟩, True.intro⟩, step21322⟩, True.intro⟩, step21323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15954 : Forces 16 158 13 [1,3,0,12,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19560
  decide +kernel

theorem step21324 : Forces 16 158 15 [1,3,0,0,12,10,11,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step21325 : Forces 16 158 15 [1,3,14,0,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x7cf62cc96a497250712830841468a41852082902),(2,p 0x318c16a5084202108)] ?_
  decide +kernel

theorem step21326 : Forces 16 158 15 [1,3,0,14,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7cf62cf9ea4972d0714830941442083c718838c2),(209,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(416,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step25033 : Forces 16 158 17 [1,3,0,0,12,10,11,14,9,0,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b167cc5245a902d4714a30f34618830c2),(4,p 0x1f3d8b3662922d4814a38f34518828c2),(4,p 0xf98c5972d4914a40b24418820c2),(2,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step25034 : Forces 16 158 17 [1,3,16,0,12,10,11,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(645,p 0xf9ec5992d4916a40a51c78a41852082902),(323,p 0x7cf62cc96a48b52068a41842082102),(1290,p 0x18c60b5282108)] ?_
  decide +kernel

theorem step25035 : Forces 16 158 17 [1,3,0,16,12,10,11,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62cc96a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step25036 : Forces 16 158 17 [1,3,0,0,12,10,11,14,9,16,6,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step25037 : Forces 16 158 17 [1,3,0,0,12,10,11,14,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 35 ?_
  decide +kernel

theorem step23145 : Forces 16 158 16 [1,3,0,0,12,10,11,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25034⟩, step25035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25036⟩, True.intro⟩, step25037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21327 : Forces 16 158 15 [1,3,0,0,12,10,11,14,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23145
  decide +kernel

theorem step21328 : Forces 16 158 15 [1,3,0,0,12,10,11,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 10007 [(556,p 0x7cf62c7b143d89325a0e2d061482913c718838c2),(555,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step21329 : Forces 16 158 15 [1,3,0,0,12,10,11,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 4 6 11 13 22 ?_
  decide +kernel

theorem step19561 : Forces 16 158 14 [1,3,0,0,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21325⟩, step21326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21327⟩, True.intro⟩, step21328⟩, True.intro⟩, step21329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15955 : Forces 16 158 13 [1,3,0,0,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19561
  decide +kernel

theorem step15956 : Forces 16 158 13 [1,3,0,0,0,10,11,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step15957 : Forces 16 158 13 [1,3,0,0,0,10,11,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step15958 : Forces 16 158 13 [1,3,0,0,0,10,11,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step9942 : Forces 16 158 12 [1,3,0,0,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15953⟩, step15954⟩, step15955⟩, True.intro⟩, True.intro⟩, step15956⟩, True.intro⟩, step15957⟩, True.intro⟩, step15958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15959 : Forces 16 158 13 [1,3,0,0,0,10,0,11,9,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step15960 : Forces 16 158 13 [1,3,12,0,0,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step21330 : Forces 16 158 15 [1,3,0,12,0,10,0,11,9,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step21331 : Forces 16 158 15 [1,3,14,12,0,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a50739c294a)] ?_
  decide +kernel

theorem step21332 : Forces 16 158 15 [1,3,0,12,14,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(364,p 0x7cf62cf9aa48b520b94730939441c834618830c2),(181,p 0x7cf62cc96a48b520a92730839439c834518828c2),(364,p 0x3e7b1664b5245a904c939839ca2c518828c2),(546,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step21333 : Forces 16 158 15 [1,3,0,12,0,10,14,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(556,p 0x3e7b1664b5245a9029472239482c518828c2),(555,p 0x1f3d8b325a922d481e31482c418820c2),(1111,p 0x14a50529418c6),(556,p 0x5294)] ?_
  decide +kernel

theorem step21334 : Forces 16 158 15 [1,3,0,12,0,10,0,11,9,14,6,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step21335 : Forces 16 158 15 [1,3,0,12,0,10,0,11,9,0,6,14,8,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step19562 : Forces 16 158 14 [1,3,0,12,0,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21331⟩, True.intro⟩, step21332⟩, True.intro⟩, step21333⟩, True.intro⟩, True.intro⟩, step21334⟩, True.intro⟩, step21335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15961 : Forces 16 158 13 [1,3,0,12,0,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19562
  decide +kernel

theorem step15962 : Forces 16 158 13 [1,3,0,0,12,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(444,p 0xf9ec59f314916a41728e612728f34618830c2),(445,p 0xf9ec5992d4916a41324e610728d2c518828c2),(222,p 0x63185ca52488e73091c318818c2)] ?_
  decide +kernel

theorem step15963 : Forces 16 158 13 [1,3,0,0,0,10,12,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(128,p 0xf9ec59f354916a40b51c5a8c4d134618830c2),(513,p 0x7cf62cc96a48b520528e44f2c518828c2),(385,p 0x3e7b165cb5245a903cd24418820c2),(512,p 0x318c2e52923491c318818c2),(257,p 0x2108)] ?_
  decide +kernel

theorem step15964 : Forces 16 158 13 [1,3,0,0,0,10,0,11,9,12,6,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0xf9ec58f6286b1231882e59cc4cf34618830c2),(334,p 0x7cf62c7b1431892e51cc4cf34618830c2),(166,p 0x318c2239cc2c91c318818c2),(500,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step15965 : Forces 16 158 13 [1,3,0,0,0,10,0,11,9,0,6,12,8,5,2] [] Required := by
  refine collision 7 9 11 13 20 ?_
  decide +kernel

theorem step9943 : Forces 16 158 12 [1,3,0,0,0,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15960⟩, step15961⟩, step15962⟩, True.intro⟩, step15963⟩, True.intro⟩, True.intro⟩, step15964⟩, True.intro⟩, step15965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9944 : Forces 16 158 12 [1,3,0,0,0,10,0,0,9,11,6,0,8,5,2] [] Required := by
  refine priced 9999 [(256,p 0x1f3d8b1ec50f624cae59cc4d134618830c2),(385,p 0x1f3d8b1ec50c624bae51cc4cf34618830c2),(128,p 0xc63099e39cc2c91c318818c2),(513,p 0x318c2239ce2c91c318818c2),(128,p 0x2239ce2c91c318818c2),(257,p 0x739c2108)] ?_
  decide +kernel

theorem step9945 : Forces 16 158 12 [1,3,0,0,0,10,0,0,9,0,6,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4564 : Forces 16 158 11 [1,3,0,0,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step9938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9939⟩, step9940⟩, step9941⟩, True.intro⟩, step9942⟩, step9943⟩, True.intro⟩, step9944⟩, True.intro⟩, step9945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
