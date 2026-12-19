import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9546 : Forces 16 158 12 [1,3,0,10,0,8,0,0,0,0,6,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d95d728e626394834618830c2),(4,p 0x3e7b166d95d524e622394834518828c2),(4,p 0x3e63165d755320e61e294824418820c2),(2,p 0x631855344739c294a1c318818c2)] ?_
  decide +kernel

theorem step9547 : Forces 16 158 12 [1,3,11,10,0,8,0,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step9548 : Forces 16 158 12 [1,3,0,10,11,8,0,0,0,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(31,p 0x1f3d8b3ecaeb94730939441c83c718838c2),(290,p 0x1f3d8b3ecaeb94730939439c834618830c2),(31,p 0x1f3d8b36caea92730939439c834618830c2),(474,p 0x1f3d8b36caea92730839439c834518828c2),(30,p 0x1f3d8b32baea92730839439c834518828c2),(107,p 0xba69a239cc24418820c2)] ?_
  decide +kernel

theorem step15331 : Forces 16 158 13 [1,3,0,10,0,8,11,0,0,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3ecae5a0e290626394834618830c2),(4,p 0x1f3d8b36cae520e250622394834518828c2),(4,p 0x1f318b2ebaa4a0e21061e294824418820c2),(2,p 0x18c6154c8420294a1c318818c2)] ?_
  decide +kernel

theorem step15332 : Forces 16 158 13 [1,3,12,10,0,8,11,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step15333 : Forces 16 158 13 [1,3,0,10,12,8,11,0,0,0,6,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cfb2b96838a4184a0a34618830c2),(1,p 0x7cf62cdb2b948389418420a34518828c2),(1,p 0xc630aa642101c318818c2)] ?_
  decide +kernel

theorem step19101 : Forces 16 158 14 [1,3,0,10,0,8,11,12,0,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f64b4a05a4e292626394834618830c2),(4,p 0xf9ec59b64b4a0524e252622394834518828c2),(4,p 0x7cc62cbae525025271e294824418820c2),(2,p 0x63185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step19102 : Forces 16 158 14 [1,3,13,10,0,8,11,12,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19103 : Forces 16 158 14 [1,3,0,10,13,8,11,12,0,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step22974 : Forces 16 158 16 [1,3,0,10,0,8,11,12,13,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step22975 : Forces 16 158 16 [1,3,15,10,0,8,11,12,13,0,6,0,9,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step22976 : Forces 16 158 16 [1,3,0,10,15,8,11,12,13,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step25839 : Forces 16 158 18 [1,3,0,10,0,8,11,12,13,15,6,0,9,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25840 : Forces 16 158 18 [1,3,17,10,0,8,11,12,13,15,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step25841 : Forces 16 158 18 [1,3,0,10,17,8,11,12,13,15,6,0,9,5,2] [] Required := by
  refine collision 3 7 7 11 46 ?_
  decide +kernel

theorem step25842 : Forces 16 158 18 [1,3,0,10,0,8,11,12,13,15,6,17,9,5,2] [] Required := by
  refine collision 5 8 11 14 31 ?_
  decide +kernel

theorem step24855 : Forces 16 158 17 [1,3,0,10,0,8,11,12,13,15,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25840⟩, True.intro⟩, step25841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22977 : Forces 16 158 16 [1,3,0,10,0,8,11,12,13,15,6,0,9,5,2] [] Required := by
  refine advance 12 15 ?_ step24855
  decide +kernel

theorem step22978 : Forces 16 158 16 [1,3,0,10,0,8,11,12,13,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 11 15 31 ?_
  decide +kernel

theorem step21115 : Forces 16 158 15 [1,3,0,10,0,8,11,12,13,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step22974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22975⟩, True.intro⟩, step22976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22977⟩, True.intro⟩, step22978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19104 : Forces 16 158 14 [1,3,0,10,0,8,11,12,13,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21115
  decide +kernel

theorem step19105 : Forces 16 158 14 [1,3,0,10,0,8,11,12,0,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step19106 : Forces 16 158 14 [1,3,0,10,0,8,11,12,0,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step15334 : Forces 16 158 13 [1,3,0,10,0,8,11,12,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19102⟩, True.intro⟩, step19103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19104⟩, step19105⟩, True.intro⟩, step19106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19107 : Forces 16 158 14 [1,3,0,10,0,8,11,0,12,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19108 : Forces 16 158 14 [1,3,13,10,0,8,11,0,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19109 : Forces 16 158 14 [1,3,0,10,13,8,11,0,12,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step22979 : Forces 16 158 16 [1,3,0,10,0,8,11,13,12,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step22980 : Forces 16 158 16 [1,3,15,10,0,8,11,13,12,0,6,0,9,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step22981 : Forces 16 158 16 [1,3,0,10,15,8,11,13,12,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step25843 : Forces 16 158 18 [1,3,0,10,0,8,11,13,12,15,6,0,9,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25844 : Forces 16 158 18 [1,3,17,10,0,8,11,13,12,15,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step25845 : Forces 16 158 18 [1,3,0,10,17,8,11,13,12,15,6,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step25846 : Forces 16 158 18 [1,3,0,10,0,8,11,13,12,15,6,17,9,5,2] [] Required := by
  refine collision 8 11 11 15 33 ?_
  decide +kernel

theorem step24856 : Forces 16 158 17 [1,3,0,10,0,8,11,13,12,15,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25844⟩, True.intro⟩, step25845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22982 : Forces 16 158 16 [1,3,0,10,0,8,11,13,12,15,6,0,9,5,2] [] Required := by
  refine advance 12 15 ?_ step24856
  decide +kernel

theorem step22983 : Forces 16 158 16 [1,3,0,10,0,8,11,13,12,0,6,15,9,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step21116 : Forces 16 158 15 [1,3,0,10,0,8,11,13,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step22979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22980⟩, True.intro⟩, step22981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22982⟩, True.intro⟩, step22983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19110 : Forces 16 158 14 [1,3,0,10,0,8,11,13,12,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21116
  decide +kernel

theorem step19111 : Forces 16 158 14 [1,3,0,10,0,8,11,0,12,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step19112 : Forces 16 158 14 [1,3,0,10,0,8,11,0,12,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step15335 : Forces 16 158 13 [1,3,0,10,0,8,11,0,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19108⟩, True.intro⟩, step19109⟩, True.intro⟩, True.intro⟩, step19110⟩, True.intro⟩, step19111⟩, True.intro⟩, step19112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15336 : Forces 16 158 13 [1,3,0,10,0,8,11,0,0,12,6,0,9,5,2] [] Required := by
  refine priced 10003 [(333,p 0xf9ec58f628dae5a0e2d0622414834618830c2),(334,p 0xf9ec58f628cae5a0e290622394834618830c2),(333,p 0x6cc62cba6420e21061a294824418820c2)] ?_
  decide +kernel

theorem step15337 : Forces 16 158 13 [1,3,0,10,0,8,11,0,0,0,6,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ecae5a0e290626394834618830c2),(4,p 0x36cae520e250622394834518828c2),(4,p 0x2ebaa4a0e21061e294824418820c2),(2,p 0x154c8420294a1c318818c2)] ?_
  decide +kernel

theorem step9549 : Forces 16 158 12 [1,3,0,10,0,8,11,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15332⟩, True.intro⟩, step15333⟩, True.intro⟩, True.intro⟩, step15334⟩, step15335⟩, step15336⟩, True.intro⟩, step15337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15338 : Forces 16 158 13 [1,3,0,10,0,8,0,11,0,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3ec96941728e626394834618830c2),(4,p 0x1f3d8b36c96941524e622394834518828c2),(4,p 0x1f318b2eb94941320e61e294824418820c2),(2,p 0xc630a92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step15339 : Forces 16 158 13 [1,3,12,10,0,8,0,11,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step15340 : Forces 16 158 13 [1,3,0,10,12,8,0,11,0,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(34,p 0xf9ec59f64b4a0b94730939441c83c718838c2),(326,p 0xf9ec59f64b4a0b94730939439c834618830c2),(34,p 0xf9ec59b64b4a0a92730939439c834618830c2),(411,p 0xf9ec59b64b4a0a92730839439c834518828c2),(34,p 0xf9ec5995cb4a0a92730839439c834518828c2),(120,p 0x63185d325282239cc24418820c2)] ?_
  decide +kernel

theorem step19113 : Forces 16 158 14 [1,3,0,10,0,8,12,11,0,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f64b4a05a4e292626394834618830c2),(4,p 0xf9ec59b64b4a0524e252622394834518828c2),(4,p 0x7cc62cbae525025271e294824418820c2),(2,p 0x63185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step19114 : Forces 16 158 14 [1,3,13,10,0,8,12,11,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19115 : Forces 16 158 14 [1,3,0,10,13,8,12,11,0,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step22984 : Forces 16 158 16 [1,3,0,10,0,8,12,11,13,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step22985 : Forces 16 158 16 [1,3,15,10,0,8,12,11,13,0,6,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x1f358b2e5a9229481e3148),(1,p 0xc98c59729491a2948)] ?_
  decide +kernel

theorem step22986 : Forces 16 158 16 [1,3,0,10,15,8,12,11,13,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step25847 : Forces 16 158 18 [1,3,0,10,0,8,12,11,13,15,6,0,9,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25848 : Forces 16 158 18 [1,3,17,10,0,8,12,11,13,15,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step25849 : Forces 16 158 18 [1,3,0,10,17,8,12,11,13,15,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62c63142c518828c2)] ?_
  decide +kernel

theorem step25850 : Forces 16 158 18 [1,3,0,10,0,8,12,11,13,15,6,17,9,5,2] [] Required := by
  refine collision 5 8 11 14 31 ?_
  decide +kernel

theorem step24857 : Forces 16 158 17 [1,3,0,10,0,8,12,11,13,15,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25848⟩, True.intro⟩, step25849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22987 : Forces 16 158 16 [1,3,0,10,0,8,12,11,13,15,6,0,9,5,2] [] Required := by
  refine advance 12 15 ?_ step24857
  decide +kernel

theorem step22988 : Forces 16 158 16 [1,3,0,10,0,8,12,11,13,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 11 15 31 ?_
  decide +kernel

theorem step21117 : Forces 16 158 15 [1,3,0,10,0,8,12,11,13,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step22984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22985⟩, True.intro⟩, step22986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22987⟩, True.intro⟩, step22988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19116 : Forces 16 158 14 [1,3,0,10,0,8,12,11,13,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21117
  decide +kernel

theorem step19117 : Forces 16 158 14 [1,3,0,10,0,8,12,11,0,13,6,0,9,5,2] [] Required := by
  refine priced 9998 [(645,p 0x7cf62c7b1464b4a05a4e292622414834618830c2),(161,p 0x7cf62c63145cb4a04a4e25261e314824418820c2),(162,p 0x18c6094a4294a1c318818c2),(806,p 0x94a418c6)] ?_
  decide +kernel

theorem step19118 : Forces 16 158 14 [1,3,0,10,0,8,12,11,0,0,6,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f64b4a05a4e292626394834618830c2),(4,p 0x1b64b4a0524e252622394834518828c2),(4,p 0xbae525025271e294824418820c2),(2,p 0x5494a4294a1c318818c2)] ?_
  decide +kernel

theorem step15341 : Forces 16 158 13 [1,3,0,10,0,8,12,11,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19114⟩, True.intro⟩, step19115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19116⟩, step19117⟩, True.intro⟩, step19118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19119 : Forces 16 158 14 [1,3,0,10,0,8,0,11,12,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19120 : Forces 16 158 14 [1,3,13,10,0,8,0,11,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19121 : Forces 16 158 14 [1,3,0,10,13,8,0,11,12,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step22989 : Forces 16 158 16 [1,3,0,10,0,8,13,11,12,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step22990 : Forces 16 158 16 [1,3,15,10,0,8,13,11,12,0,6,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x1f358b2e5a9229481e3148),(1,p 0xc98c59729491a2948)] ?_
  decide +kernel

theorem step22991 : Forces 16 158 16 [1,3,0,10,15,8,13,11,12,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step22992 : Forces 16 158 16 [1,3,0,10,0,8,13,11,12,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step22993 : Forces 16 158 16 [1,3,0,10,0,8,13,11,12,0,6,15,9,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step21118 : Forces 16 158 15 [1,3,0,10,0,8,13,11,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step22989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22990⟩, True.intro⟩, step22991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22992⟩, True.intro⟩, step22993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19122 : Forces 16 158 14 [1,3,0,10,0,8,13,11,12,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21118
  decide +kernel

theorem step19123 : Forces 16 158 14 [1,3,0,10,0,8,0,11,12,13,6,0,9,5,2] [] Required := by
  refine priced 10003 [(667,p 0x3e7b163d8a18c49728e622394834618830c2),(111,p 0xf9ac59320e61a314824418820c2),(222,p 0xd98c59320e61a314824418820c2)] ?_
  decide +kernel

theorem step19124 : Forces 16 158 14 [1,3,0,10,0,8,0,11,12,0,6,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step15342 : Forces 16 158 13 [1,3,0,10,0,8,0,11,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19120⟩, True.intro⟩, step19121⟩, True.intro⟩, step19122⟩, True.intro⟩, True.intro⟩, step19123⟩, True.intro⟩, step19124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15343 : Forces 16 158 13 [1,3,0,10,0,8,0,11,0,12,6,0,9,5,2] [] Required := by
  refine priced 42 [(3,p 0xf9ec58f628c96941728e622394834618830c2),(1,p 0x6cc62cb94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step15344 : Forces 16 158 13 [1,3,0,10,0,8,0,11,0,0,6,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ec96941728e626394834618830c2),(4,p 0x36c96941524e622394834518828c2),(4,p 0x2eb94941320e61e294824418820c2),(2,p 0xa92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step9550 : Forces 16 158 12 [1,3,0,10,0,8,0,11,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15339⟩, True.intro⟩, step15340⟩, True.intro⟩, step15341⟩, True.intro⟩, step15342⟩, step15343⟩, True.intro⟩, step15344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15345 : Forces 16 158 13 [1,3,0,10,0,8,0,0,11,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step15346 : Forces 16 158 13 [1,3,12,10,0,8,0,0,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step15347 : Forces 16 158 13 [1,3,0,10,12,8,0,0,11,0,6,0,9,5,2] [] Required := by
  refine priced 68 [(3,p 0xf9ec59f31492eb94730939439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834518828c2),(1,p 0xf9cc5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step19125 : Forces 16 158 14 [1,3,0,10,0,8,12,0,11,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19126 : Forces 16 158 14 [1,3,13,10,0,8,12,0,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19127 : Forces 16 158 14 [1,3,0,10,13,8,12,0,11,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step22994 : Forces 16 158 16 [1,3,0,10,0,8,12,13,11,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step22995 : Forces 16 158 16 [1,3,15,10,0,8,12,13,11,0,6,0,9,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step22996 : Forces 16 158 16 [1,3,0,10,15,8,12,13,11,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step25851 : Forces 16 158 18 [1,3,0,10,0,8,12,13,11,15,6,0,9,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25852 : Forces 16 158 18 [1,3,17,10,0,8,12,13,11,15,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step25853 : Forces 16 158 18 [1,3,0,10,17,8,12,13,11,15,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step25854 : Forces 16 158 18 [1,3,0,10,0,8,12,13,11,15,6,17,9,5,2] [] Required := by
  refine collision 5 8 11 15 33 ?_
  decide +kernel

theorem step24858 : Forces 16 158 17 [1,3,0,10,0,8,12,13,11,15,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25852⟩, True.intro⟩, step25853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22997 : Forces 16 158 16 [1,3,0,10,0,8,12,13,11,15,6,0,9,5,2] [] Required := by
  refine advance 12 15 ?_ step24858
  decide +kernel

theorem step22998 : Forces 16 158 16 [1,3,0,10,0,8,12,13,11,0,6,15,9,5,2] [] Required := by
  refine collision 7 9 11 13 24 ?_
  decide +kernel

theorem step21119 : Forces 16 158 15 [1,3,0,10,0,8,12,13,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step22994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22995⟩, True.intro⟩, step22996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22997⟩, True.intro⟩, step22998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19128 : Forces 16 158 14 [1,3,0,10,0,8,12,13,11,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21119
  decide +kernel

theorem step19129 : Forces 16 158 14 [1,3,0,10,0,8,12,0,11,13,6,0,9,5,2] [] Required := by
  refine priced 42 [(3,p 0x7cf62c7b1431892e5a0e290622394834618830c2),(1,p 0x1b318b26420e21061a294824418820c2)] ?_
  decide +kernel

theorem step19130 : Forces 16 158 14 [1,3,0,10,0,8,12,0,11,0,6,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step15348 : Forces 16 158 13 [1,3,0,10,0,8,12,0,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19126⟩, True.intro⟩, step19127⟩, True.intro⟩, True.intro⟩, step19128⟩, True.intro⟩, step19129⟩, True.intro⟩, step19130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19131 : Forces 16 158 14 [1,3,0,10,0,8,0,12,11,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19132 : Forces 16 158 14 [1,3,13,10,0,8,0,12,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19133 : Forces 16 158 14 [1,3,0,10,13,8,0,12,11,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step22999 : Forces 16 158 16 [1,3,0,10,0,8,13,12,11,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step23000 : Forces 16 158 16 [1,3,15,10,0,8,13,12,11,0,6,0,9,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step23001 : Forces 16 158 16 [1,3,0,10,15,8,13,12,11,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step23002 : Forces 16 158 16 [1,3,0,10,0,8,13,12,11,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step23003 : Forces 16 158 16 [1,3,0,10,0,8,13,12,11,0,6,15,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step21120 : Forces 16 158 15 [1,3,0,10,0,8,13,12,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step22999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23000⟩, True.intro⟩, step23001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23002⟩, True.intro⟩, step23003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19134 : Forces 16 158 14 [1,3,0,10,0,8,13,12,11,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21120
  decide +kernel

theorem step19135 : Forces 16 158 14 [1,3,0,10,0,8,0,12,11,13,6,0,9,5,2] [] Required := by
  refine priced 10003 [(667,p 0x3e7b163d8a18c49728e622394834618830c2),(111,p 0xf9ac59320e61a314824418820c2),(222,p 0xd98c59320e61a314824418820c2)] ?_
  decide +kernel

theorem step19136 : Forces 16 158 14 [1,3,0,10,0,8,0,12,11,0,6,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step15349 : Forces 16 158 13 [1,3,0,10,0,8,0,12,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19132⟩, True.intro⟩, step19133⟩, True.intro⟩, step19134⟩, True.intro⟩, True.intro⟩, step19135⟩, True.intro⟩, step19136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15350 : Forces 16 158 13 [1,3,0,10,0,8,0,0,11,12,6,0,9,5,2] [] Required := by
  refine priced 10003 [(333,p 0xf9ec58f6286b125d728e626394834618830c2),(334,p 0xf9ec58f62863125d728e622394834618830c2),(333,p 0x3663164d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step15351 : Forces 16 158 13 [1,3,0,10,0,8,0,0,11,0,6,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step9551 : Forces 16 158 12 [1,3,0,10,0,8,0,0,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15346⟩, True.intro⟩, step15347⟩, True.intro⟩, step15348⟩, step15349⟩, True.intro⟩, step15350⟩, True.intro⟩, step15351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9552 : Forces 16 158 12 [1,3,0,10,0,8,0,0,0,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(769,p 0x1f3d8b1ec5195d728e622394834618830c2),(257,p 0x9a239ce1c318818c2),(512,p 0x94a439ce)] ?_
  decide +kernel

theorem step9553 : Forces 16 158 12 [1,3,0,10,0,8,0,0,0,0,6,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d95d728e626394834618830c2),(4,p 0x6d95d524e622394834518828c2),(4,p 0x5d755320e61e294824418820c2),(2,p 0x55344739c294a1c318818c2)] ?_
  decide +kernel

theorem step4409 : Forces 16 158 11 [1,3,0,10,0,8,0,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step9546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9547⟩, True.intro⟩, step9548⟩, True.intro⟩, step9549⟩, step9550⟩, step9551⟩, step9552⟩, True.intro⟩, step9553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4410 : Forces 16 158 11 [1,3,0,0,10,8,0,0,0,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(568,p 0x3e7b167d95d728e612728f34618830c2),(63,p 0x3e7b166d95d524e612728f34518828c2),(63,p 0x3e7b166575d324e610728f34518828c2),(126,p 0x3e7b165d755324e610728d2c418820c2),(347,p 0xc630aa688e73891c318818c2)] ?_
  decide +kernel

theorem step9554 : Forces 16 158 12 [1,3,0,0,0,8,10,0,0,0,6,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d95cb41c520c4cf34618830c2),(4,p 0x3e7b166d95ca41c4a0c44f34518828c2),(4,p 0x3e63165d754941c420c3cb24418820c2),(2,p 0xc630aa642102c91c318818c2)] ?_
  decide +kernel

theorem step9555 : Forces 16 158 12 [1,3,11,0,0,8,10,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step15352 : Forces 16 158 13 [1,3,0,11,0,8,10,0,0,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3ecae5a0e290626394834618830c2),(4,p 0x1f3d8b36cae520e250622394834518828c2),(4,p 0x1f318b2ebaa4a0e21061e294824418820c2),(2,p 0x18c6154c8420294a1c318818c2)] ?_
  decide +kernel

theorem step15353 : Forces 16 158 13 [1,3,12,11,0,8,10,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step15354 : Forces 16 158 13 [1,3,0,11,12,8,10,0,0,0,6,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cfb2b96838a4184a0a34618830c2),(1,p 0x7cf62cdb2b948389418420a34518828c2),(1,p 0xc630aa642101c318818c2)] ?_
  decide +kernel

theorem step19137 : Forces 16 158 14 [1,3,0,11,0,8,10,12,0,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f64b4a05a4e292626394834618830c2),(4,p 0xf9ec59b64b4a0524e252622394834518828c2),(4,p 0x7cc62cbae525025271e294824418820c2),(2,p 0x63185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step19138 : Forces 16 158 14 [1,3,13,11,0,8,10,12,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19139 : Forces 16 158 14 [1,3,0,11,13,8,10,12,0,0,6,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b167d92d2816938a4984a4a34618830c2),(4,p 0x1f3d8b36c96940a49c4a4c34518828c2),(4,p 0xf98c5975ca4a04a4e24418820c2),(2,p 0x318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step23004 : Forces 16 158 16 [1,3,0,11,0,8,10,12,13,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step23005 : Forces 16 158 16 [1,3,15,11,0,8,10,12,13,0,6,0,9,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step23006 : Forces 16 158 16 [1,3,0,11,15,8,10,12,13,0,6,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a40b51c528c34618830c2),(4,p 0x7cf62cd98a48b520528e34518828c2),(4,p 0x3e63165cb524529024418820c2),(2,p 0xc63052941c318818c2)] ?_
  decide +kernel

theorem step25855 : Forces 16 158 18 [1,3,0,11,0,8,10,12,13,15,6,0,9,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25856 : Forces 16 158 18 [1,3,17,11,0,8,10,12,13,15,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step25857 : Forces 16 158 18 [1,3,0,11,17,8,10,12,13,15,6,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 28 ?_
  decide +kernel

theorem step25858 : Forces 16 158 18 [1,3,0,11,0,8,10,12,13,15,6,17,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x26394834618830c2),(4,p 0x22394834518828c2),(4,p 0x1e294824418820c2),(2,p 0x294a1c318818c2)] ?_
  decide +kernel

theorem step24859 : Forces 16 158 17 [1,3,0,11,0,8,10,12,13,15,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25856⟩, True.intro⟩, step25857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23007 : Forces 16 158 16 [1,3,0,11,0,8,10,12,13,15,6,0,9,5,2] [] Required := by
  refine advance 12 15 ?_ step24859
  decide +kernel

theorem step23008 : Forces 16 158 16 [1,3,0,11,0,8,10,12,13,0,6,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 35 ?_
  decide +kernel

theorem step21121 : Forces 16 158 15 [1,3,0,11,0,8,10,12,13,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step23004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23005⟩, True.intro⟩, step23006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23007⟩, True.intro⟩, step23008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19140 : Forces 16 158 14 [1,3,0,11,0,8,10,12,13,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21121
  decide +kernel

theorem step19141 : Forces 16 158 14 [1,3,0,11,0,8,10,12,0,13,6,0,9,5,2] [] Required := by
  refine priced 9998 [(645,p 0x7cf62c7b1464b4a05a4e292622414834618830c2),(161,p 0x7cf62c63145cb4a04a4e25261e314824418820c2),(162,p 0x18c6094a4294a1c318818c2),(806,p 0x94a418c6)] ?_
  decide +kernel

theorem step19142 : Forces 16 158 14 [1,3,0,11,0,8,10,12,0,0,6,13,9,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step15355 : Forces 16 158 13 [1,3,0,11,0,8,10,12,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19138⟩, True.intro⟩, step19139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19140⟩, step19141⟩, True.intro⟩, step19142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19143 : Forces 16 158 14 [1,3,0,11,0,8,10,0,12,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19144 : Forces 16 158 14 [1,3,13,11,0,8,10,0,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19145 : Forces 16 158 14 [1,3,0,11,13,8,10,0,12,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step23009 : Forces 16 158 16 [1,3,0,11,0,8,10,13,12,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step23010 : Forces 16 158 16 [1,3,15,11,0,8,10,13,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step23011 : Forces 16 158 16 [1,3,0,11,15,8,10,13,12,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step25859 : Forces 16 158 18 [1,3,0,11,0,8,10,13,12,15,6,0,9,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25860 : Forces 16 158 18 [1,3,17,11,0,8,10,13,12,15,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step25861 : Forces 16 158 18 [1,3,0,11,17,8,10,13,12,15,6,0,9,5,2] [] Required := by
  refine collision 3 7 7 11 46 ?_
  decide +kernel

theorem step25862 : Forces 16 158 18 [1,3,0,11,0,8,10,13,12,15,6,17,9,5,2] [] Required := by
  refine collision 8 11 11 15 33 ?_
  decide +kernel

theorem step24860 : Forces 16 158 17 [1,3,0,11,0,8,10,13,12,15,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25860⟩, True.intro⟩, step25861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23012 : Forces 16 158 16 [1,3,0,11,0,8,10,13,12,15,6,0,9,5,2] [] Required := by
  refine advance 12 15 ?_ step24860
  decide +kernel

theorem step23013 : Forces 16 158 16 [1,3,0,11,0,8,10,13,12,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 11 15 31 ?_
  decide +kernel

theorem step21122 : Forces 16 158 15 [1,3,0,11,0,8,10,13,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step23009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23010⟩, True.intro⟩, step23011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23012⟩, True.intro⟩, step23013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19146 : Forces 16 158 14 [1,3,0,11,0,8,10,13,12,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21122
  decide +kernel

theorem step19147 : Forces 16 158 14 [1,3,0,11,0,8,10,0,12,13,6,0,9,5,2] [] Required := by
  refine priced 10002 [(714,p 0x7cf62c7b1431892e5a0e290622394834618830c2),(80,p 0x3e7b16318a2e4a0e25061e314824418820c2),(317,p 0x8420294a1c318818c2),(476,p 0x4210)] ?_
  decide +kernel

theorem step19148 : Forces 16 158 14 [1,3,0,11,0,8,10,0,12,0,6,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step15356 : Forces 16 158 13 [1,3,0,11,0,8,10,0,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19144⟩, True.intro⟩, step19145⟩, True.intro⟩, True.intro⟩, step19146⟩, True.intro⟩, step19147⟩, True.intro⟩, step19148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15357 : Forces 16 158 13 [1,3,0,11,0,8,10,0,0,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step15358 : Forces 16 158 13 [1,3,0,11,0,8,10,0,0,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step9556 : Forces 16 158 12 [1,3,0,11,0,8,10,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15353⟩, True.intro⟩, step15354⟩, True.intro⟩, True.intro⟩, step15355⟩, step15356⟩, step15357⟩, True.intro⟩, step15358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9557 : Forces 16 158 12 [1,3,0,0,11,8,10,0,0,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(516,p 0x1f3d8b3ecae5a0e290612828f34618830c2),(129,p 0x1f3d8b36cae520e250610828f34518828c2),(129,p 0x1f3d8b32bae4a0e250610828f2c518828c2),(129,p 0xd98c5974d3210710830b1c318818c2),(323,p 0x318c2a99084091c318818c2)] ?_
  decide +kernel

theorem step9558 : Forces 16 158 12 [1,3,0,0,0,8,10,11,0,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(122,p 0x1f3d8b3ec96940b49c5a4c4d134618830c2),(122,p 0x1f3d8b36b96940a49c4a4c44f2c518828c2),(244,p 0x1f3d8b32b96940a49c4a4c44f2c518828c2),(488,p 0x1f3d8b32b96940a49c4a4c44f2c418820c2),(609,p 0x318c2e4a522c91c318818c2)] ?_
  decide +kernel

theorem step15359 : Forces 16 158 13 [1,3,0,0,0,8,10,0,11,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step15360 : Forces 16 158 13 [1,3,12,0,0,8,10,0,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step19149 : Forces 16 158 14 [1,3,0,12,0,8,10,0,11,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19150 : Forces 16 158 14 [1,3,13,12,0,8,10,0,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19151 : Forces 16 158 14 [1,3,0,12,13,8,10,0,11,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step23014 : Forces 16 158 16 [1,3,0,12,0,8,10,13,11,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step23015 : Forces 16 158 16 [1,3,15,12,0,8,10,13,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step23016 : Forces 16 158 16 [1,3,0,12,15,8,10,13,11,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step25863 : Forces 16 158 18 [1,3,0,12,0,8,10,13,11,15,6,0,9,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25864 : Forces 16 158 18 [1,3,17,12,0,8,10,13,11,15,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step25865 : Forces 16 158 18 [1,3,0,12,17,8,10,13,11,15,6,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ec58f628631234618830c2),(4,p 0xf9ec58d628631234518828c2),(4,p 0x3e631624418820c2),(2,p 0x63181c318818c2)] ?_
  decide +kernel

theorem step25866 : Forces 16 158 18 [1,3,0,12,0,8,10,13,11,15,6,17,9,5,2] [] Required := by
  refine collision 5 8 11 14 31 ?_
  decide +kernel

theorem step24861 : Forces 16 158 17 [1,3,0,12,0,8,10,13,11,15,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25864⟩, True.intro⟩, step25865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23017 : Forces 16 158 16 [1,3,0,12,0,8,10,13,11,15,6,0,9,5,2] [] Required := by
  refine advance 12 15 ?_ step24861
  decide +kernel

theorem step23018 : Forces 16 158 16 [1,3,0,12,0,8,10,13,11,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 11 15 31 ?_
  decide +kernel

theorem step21123 : Forces 16 158 15 [1,3,0,12,0,8,10,13,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step23014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23015⟩, True.intro⟩, step23016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23017⟩, True.intro⟩, step23018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19152 : Forces 16 158 14 [1,3,0,12,0,8,10,13,11,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21123
  decide +kernel

theorem step19153 : Forces 16 158 14 [1,3,0,12,0,8,10,0,11,13,6,0,9,5,2] [] Required := by
  refine priced 10002 [(714,p 0x7cf62c7b1431892e5a0e290622394834618830c2),(80,p 0x3e7b16318a2e4a0e25061e314824418820c2),(317,p 0x8420294a1c318818c2),(476,p 0x4210)] ?_
  decide +kernel

theorem step19154 : Forces 16 158 14 [1,3,0,12,0,8,10,0,11,0,6,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step15361 : Forces 16 158 13 [1,3,0,12,0,8,10,0,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19150⟩, True.intro⟩, step19151⟩, True.intro⟩, True.intro⟩, step19152⟩, True.intro⟩, step19153⟩, True.intro⟩, step19154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15362 : Forces 16 158 13 [1,3,0,0,12,8,10,0,11,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(524,p 0xf9ec59f31492e5a0e290612828f34618830c2),(75,p 0xf9ec59b31492e5a0e250612828f34618830c2),(75,p 0xf9ec59b31492e520e250610828f34518828c2),(150,p 0xf9ec5972d492a4a0e250610828d2c418820c2),(337,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step15363 : Forces 16 158 13 [1,3,0,0,0,8,10,12,11,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(272,p 0xf9ec59f314916a40b51c5a8c4d134618830c2),(136,p 0x7cf62cc96a48b520528e44f2c518828c2),(136,p 0x7cf62cc96a48b520528e44d24418820c2),(612,p 0x3e6b165cb52452903cd24418820c2),(341,p 0xc6305a943491c318818c2)] ?_
  decide +kernel

theorem step15364 : Forces 16 158 13 [1,3,0,0,0,8,10,0,11,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step15365 : Forces 16 158 13 [1,3,0,0,0,8,10,0,11,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step9559 : Forces 16 158 12 [1,3,0,0,0,8,10,0,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15360⟩, step15361⟩, step15362⟩, True.intro⟩, True.intro⟩, step15363⟩, True.intro⟩, step15364⟩, True.intro⟩, step15365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9560 : Forces 16 158 12 [1,3,0,0,0,8,10,0,0,11,6,0,9,5,2] [] Required := by
  refine priced 10004 [(541,p 0x1f3d8b1ec5195cb41c520c4cf34618830c2),(180,p 0x1f3d8b1ec5195cb41c520c44f2c518828c2),(180,p 0xc630aa2420e2c91c318818c2),(450,p 0x318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step9561 : Forces 16 158 12 [1,3,0,0,0,8,10,0,0,0,6,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d95cb41c520c4cf34618830c2),(4,p 0x6d95ca41c4a0c44f34518828c2),(4,p 0x5d754941c420c3cb24418820c2),(2,p 0xaa642102c91c318818c2)] ?_
  decide +kernel

theorem step4411 : Forces 16 158 11 [1,3,0,0,0,8,10,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step9554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9555⟩, step9556⟩, step9557⟩, True.intro⟩, True.intro⟩, step9558⟩, step9559⟩, step9560⟩, True.intro⟩, step9561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
