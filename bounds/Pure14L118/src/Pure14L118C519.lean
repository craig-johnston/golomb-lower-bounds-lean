import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32988 : Forces 14 118 11 [1,3,0,0,9,0,0,8,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step32989 : Forces 14 118 11 [1,3,10,0,9,0,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step62862 : Forces 14 118 12 [1,3,0,10,9,0,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step62863 : Forces 14 118 12 [1,3,11,10,9,0,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step109113 : Forces 14 118 13 [1,3,0,10,9,11,0,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step109114 : Forces 14 118 13 [1,3,12,10,9,11,0,8,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step109115 : Forces 14 118 13 [1,3,0,10,9,11,12,8,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step109116 : Forces 14 118 13 [1,3,0,10,9,11,0,8,6,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step109117 : Forces 14 118 13 [1,3,0,10,9,11,0,8,6,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step62864 : Forces 14 118 12 [1,3,0,10,9,11,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109115⟩, True.intro⟩, True.intro⟩, step109116⟩, step109117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62865 : Forces 14 118 12 [1,3,0,10,9,0,11,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step62866 : Forces 14 118 12 [1,3,0,10,9,0,0,8,6,11,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab415549314418834618830c2),(445,p 0x366ad4356916b4154c831431882c518828c2),(111,p 0x1b356a16b4954c731431882c518828c2),(111,p 0x1b356a16b49544731431882c518828c2)] ?_
  decide +kernel

theorem step109118 : Forces 14 118 13 [1,3,0,10,9,0,0,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step109119 : Forces 14 118 13 [1,3,12,10,9,0,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step148239 : Forces 14 118 14 [1,3,0,10,9,12,0,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step148240 : Forces 14 118 14 [1,3,13,10,9,12,0,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148241 : Forces 14 118 14 [1,3,0,10,9,12,13,8,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step148242 : Forces 14 118 14 [1,3,0,10,9,12,0,8,6,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step109120 : Forces 14 118 13 [1,3,0,10,9,12,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148241⟩, True.intro⟩, True.intro⟩, step148242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148243 : Forces 14 118 14 [1,3,0,10,9,0,12,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148244 : Forces 14 118 14 [1,3,13,10,9,0,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step177101 : Forces 14 118 16 [1,3,0,10,9,13,12,8,6,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177102 : Forces 14 118 16 [1,3,15,10,9,13,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step177103 : Forces 14 118 16 [1,3,0,10,9,13,12,8,6,15,11,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step167079 : Forces 14 118 15 [1,3,0,10,9,13,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step177101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148245 : Forces 14 118 14 [1,3,0,10,9,13,12,8,6,0,11,5,2] [] Required := by
  refine advance 7 9 ?_ step167079
  decide +kernel

theorem step148246 : Forces 14 118 14 [1,3,0,10,9,0,12,8,6,13,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step109121 : Forces 14 118 13 [1,3,0,10,9,0,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148244⟩, True.intro⟩, True.intro⟩, step148245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109122 : Forces 14 118 13 [1,3,0,10,9,0,0,8,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62867 : Forces 14 118 12 [1,3,0,10,9,0,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step109118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109119⟩, True.intro⟩, True.intro⟩, step109120⟩, step109121⟩, True.intro⟩, True.intro⟩, step109122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32990 : Forces 14 118 11 [1,3,0,10,9,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62863⟩, True.intro⟩, True.intro⟩, step62864⟩, step62865⟩, True.intro⟩, True.intro⟩, step62866⟩, step62867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62868 : Forces 14 118 12 [1,3,0,0,9,10,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step62869 : Forces 14 118 12 [1,3,11,0,9,10,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step109123 : Forces 14 118 13 [1,3,0,11,9,10,0,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step109124 : Forces 14 118 13 [1,3,12,11,9,10,0,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x36d9aa48c520a92730939439c8),(715,p 0x6d529492239cc)] ?_
  decide +kernel

theorem step109125 : Forces 14 118 13 [1,3,0,11,9,10,12,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step109126 : Forces 14 118 13 [1,3,0,11,9,10,0,8,6,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step109127 : Forces 14 118 13 [1,3,0,11,9,10,0,8,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62870 : Forces 14 118 12 [1,3,0,11,9,10,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109125⟩, True.intro⟩, True.intro⟩, step109126⟩, step109127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62871 : Forces 14 118 12 [1,3,0,0,9,10,11,8,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step62872 : Forces 14 118 12 [1,3,0,0,9,10,0,8,6,11,0,5,2] [] Required := by
  refine priced 49 [(3,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x366ad435691ab41528e612728d2c518828c2),(1,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step109128 : Forces 14 118 13 [1,3,0,0,9,10,0,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step109129 : Forces 14 118 13 [1,3,12,0,9,10,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step148247 : Forces 14 118 14 [1,3,0,12,9,10,0,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step148248 : Forces 14 118 14 [1,3,13,12,9,10,0,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148249 : Forces 14 118 14 [1,3,0,12,9,10,13,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148250 : Forces 14 118 14 [1,3,0,12,9,10,0,8,6,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step109130 : Forces 14 118 13 [1,3,0,12,9,10,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148249⟩, True.intro⟩, True.intro⟩, step148250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148251 : Forces 14 118 14 [1,3,0,0,9,10,12,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step148252 : Forces 14 118 14 [1,3,13,0,9,10,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148253 : Forces 14 118 14 [1,3,0,13,9,10,12,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step148254 : Forces 14 118 14 [1,3,0,0,9,10,12,8,6,13,11,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step109131 : Forces 14 118 13 [1,3,0,0,9,10,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148252⟩, step148253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109132 : Forces 14 118 13 [1,3,0,0,9,10,0,8,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62873 : Forces 14 118 12 [1,3,0,0,9,10,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step109128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109129⟩, step109130⟩, True.intro⟩, True.intro⟩, step109131⟩, True.intro⟩, True.intro⟩, step109132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32991 : Forces 14 118 11 [1,3,0,0,9,10,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62869⟩, step62870⟩, True.intro⟩, True.intro⟩, step62871⟩, True.intro⟩, True.intro⟩, step62872⟩, step62873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62874 : Forces 14 118 12 [1,3,0,0,9,0,10,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step62875 : Forces 14 118 12 [1,3,11,0,9,0,10,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step109133 : Forces 14 118 13 [1,3,0,11,9,0,10,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step109134 : Forces 14 118 13 [1,3,12,11,9,0,10,8,6,0,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x36d98a48a520528e4c83143188),(322,p 0x36d96a48a520528e4c83143188),(323,p 0x36d96a48a520528e4473143188),(967,p 0x6d529491e318a)] ?_
  decide +kernel

theorem step148255 : Forces 14 118 14 [1,3,0,11,9,12,10,8,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step148256 : Forces 14 118 14 [1,3,13,11,9,12,10,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step148257 : Forces 14 118 14 [1,3,0,11,9,12,10,8,6,13,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step148258 : Forces 14 118 14 [1,3,0,11,9,12,10,8,6,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step109135 : Forces 14 118 13 [1,3,0,11,9,12,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148257⟩, step148258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109136 : Forces 14 118 13 [1,3,0,11,9,0,10,8,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step148259 : Forces 14 118 14 [1,3,0,11,9,0,10,8,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148260 : Forces 14 118 14 [1,3,13,11,9,0,10,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step177104 : Forces 14 118 16 [1,3,0,11,9,13,10,8,6,0,12,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177105 : Forces 14 118 16 [1,3,15,11,9,13,10,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step177106 : Forces 14 118 16 [1,3,0,11,9,13,10,8,6,15,12,5,2] [] Required := by
  refine collision 4 7 9 12 32 ?_
  decide +kernel

theorem step167080 : Forces 14 118 15 [1,3,0,11,9,13,10,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step177104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148261 : Forces 14 118 14 [1,3,0,11,9,13,10,8,6,0,12,5,2] [] Required := by
  refine advance 7 9 ?_ step167080
  decide +kernel

theorem step148262 : Forces 14 118 14 [1,3,0,11,9,0,10,8,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step109137 : Forces 14 118 13 [1,3,0,11,9,0,10,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step148259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148260⟩, True.intro⟩, True.intro⟩, step148261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62876 : Forces 14 118 12 [1,3,0,11,9,0,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109134⟩, True.intro⟩, True.intro⟩, step109135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109136⟩, step109137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109138 : Forces 14 118 13 [1,3,0,0,9,11,10,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step148263 : Forces 14 118 14 [1,3,12,0,9,11,10,8,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step148264 : Forces 14 118 14 [1,3,12,13,9,11,10,8,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step148265 : Forces 14 118 14 [1,3,12,0,9,11,10,8,6,13,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step148266 : Forces 14 118 14 [1,3,12,0,9,11,10,8,6,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step109139 : Forces 14 118 13 [1,3,12,0,9,11,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148265⟩, step148266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109140 : Forces 14 118 13 [1,3,0,12,9,11,10,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step109141 : Forces 14 118 13 [1,3,0,0,9,11,10,8,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step148267 : Forces 14 118 14 [1,3,0,0,9,11,10,8,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step148268 : Forces 14 118 14 [1,3,13,0,9,11,10,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step177107 : Forces 14 118 16 [1,3,0,13,9,11,10,8,6,0,12,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177108 : Forces 14 118 16 [1,3,15,13,9,11,10,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step177109 : Forces 14 118 16 [1,3,0,13,9,11,10,8,6,15,12,5,2] [] Required := by
  refine collision 4 8 8 12 38 ?_
  decide +kernel

theorem step167081 : Forces 14 118 15 [1,3,0,13,9,11,10,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step177107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148269 : Forces 14 118 14 [1,3,0,13,9,11,10,8,6,0,12,5,2] [] Required := by
  refine advance 7 9 ?_ step167081
  decide +kernel

theorem step148270 : Forces 14 118 14 [1,3,0,0,9,11,10,8,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step109142 : Forces 14 118 13 [1,3,0,0,9,11,10,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step148267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148268⟩, step148269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62877 : Forces 14 118 12 [1,3,0,0,9,11,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109139⟩, step109140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109141⟩, step109142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109143 : Forces 14 118 13 [1,3,0,0,9,0,10,8,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step109144 : Forces 14 118 13 [1,3,12,0,9,0,10,8,6,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step109145 : Forces 14 118 13 [1,3,0,12,9,0,10,8,6,11,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c931439882c518828c2),(555,p 0x6cd5a862d24c831431882c518828c2)] ?_
  decide +kernel

theorem step109146 : Forces 14 118 13 [1,3,0,0,9,12,10,8,6,11,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0x6cd5a86ad2356816b39134618830c2),(702,p 0x366ad4356918b40f2c518828c2),(527,p 0x91c318818c2)] ?_
  decide +kernel

theorem step109147 : Forces 14 118 13 [1,3,0,0,9,0,10,8,6,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62878 : Forces 14 118 12 [1,3,0,0,9,0,10,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step109143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109144⟩, step109145⟩, True.intro⟩, step109146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62879 : Forces 14 118 12 [1,3,0,0,9,0,10,8,6,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step32992 : Forces 14 118 11 [1,3,0,0,9,0,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62875⟩, step62876⟩, True.intro⟩, step62877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62878⟩, step62879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32993 : Forces 14 118 11 [1,3,0,0,9,0,0,8,6,10,0,5,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step62880 : Forces 14 118 12 [1,3,0,0,9,0,0,8,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step62881 : Forces 14 118 12 [1,3,11,0,9,0,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step109148 : Forces 14 118 13 [1,3,0,11,9,0,0,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step109149 : Forces 14 118 13 [1,3,12,11,9,0,0,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step148271 : Forces 14 118 14 [1,3,0,11,9,12,0,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step148272 : Forces 14 118 14 [1,3,13,11,9,12,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step148273 : Forces 14 118 14 [1,3,0,11,9,12,13,8,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step148274 : Forces 14 118 14 [1,3,0,11,9,12,0,8,6,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step109150 : Forces 14 118 13 [1,3,0,11,9,12,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148273⟩, True.intro⟩, True.intro⟩, step148274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109151 : Forces 14 118 13 [1,3,0,11,9,0,12,8,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step109152 : Forces 14 118 13 [1,3,0,11,9,0,0,8,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step62882 : Forces 14 118 12 [1,3,0,11,9,0,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step109148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109149⟩, True.intro⟩, True.intro⟩, step109150⟩, step109151⟩, True.intro⟩, True.intro⟩, step109152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109153 : Forces 14 118 13 [1,3,0,0,9,11,0,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step109154 : Forces 14 118 13 [1,3,12,0,9,11,0,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step148275 : Forces 14 118 14 [1,3,0,12,9,11,0,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step148276 : Forces 14 118 14 [1,3,13,12,9,11,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step148277 : Forces 14 118 14 [1,3,0,12,9,11,13,8,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148278 : Forces 14 118 14 [1,3,0,12,9,11,0,8,6,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step109155 : Forces 14 118 13 [1,3,0,12,9,11,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148277⟩, True.intro⟩, True.intro⟩, step148278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109156 : Forces 14 118 13 [1,3,0,0,9,11,12,8,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step109157 : Forces 14 118 13 [1,3,0,0,9,11,0,8,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step62883 : Forces 14 118 12 [1,3,0,0,9,11,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step109153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109154⟩, step109155⟩, True.intro⟩, True.intro⟩, step109156⟩, True.intro⟩, True.intro⟩, step109157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109158 : Forces 14 118 13 [1,3,0,0,9,0,11,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step109159 : Forces 14 118 13 [1,3,12,0,9,0,11,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step148279 : Forces 14 118 14 [1,3,0,12,9,0,11,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148280 : Forces 14 118 14 [1,3,13,12,9,0,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182865 : Forces 14 118 17 [1,3,0,12,9,13,11,8,6,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182866 : Forces 14 118 17 [1,3,16,12,9,13,11,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step182867 : Forces 14 118 17 [1,3,0,12,9,13,11,8,6,16,10,5,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step177110 : Forces 14 118 16 [1,3,0,12,9,13,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step182865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167082 : Forces 14 118 15 [1,3,0,12,9,13,11,8,6,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step177110
  decide +kernel

theorem step148281 : Forces 14 118 14 [1,3,0,12,9,13,11,8,6,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step167082
  decide +kernel

theorem step148282 : Forces 14 118 14 [1,3,0,12,9,0,11,8,6,13,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step109160 : Forces 14 118 13 [1,3,0,12,9,0,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148280⟩, True.intro⟩, True.intro⟩, step148281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148283 : Forces 14 118 14 [1,3,0,0,9,12,11,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step148284 : Forces 14 118 14 [1,3,13,0,9,12,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182868 : Forces 14 118 17 [1,3,0,13,9,12,11,8,6,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182869 : Forces 14 118 17 [1,3,16,13,9,12,11,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step182870 : Forces 14 118 17 [1,3,0,13,9,12,11,8,6,16,10,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step177111 : Forces 14 118 16 [1,3,0,13,9,12,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step182868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167083 : Forces 14 118 15 [1,3,0,13,9,12,11,8,6,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step177111
  decide +kernel

theorem step148285 : Forces 14 118 14 [1,3,0,13,9,12,11,8,6,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step167083
  decide +kernel

theorem step148286 : Forces 14 118 14 [1,3,0,0,9,12,11,8,6,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step109161 : Forces 14 118 13 [1,3,0,0,9,12,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148284⟩, step148285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109162 : Forces 14 118 13 [1,3,0,0,9,0,11,8,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step62884 : Forces 14 118 12 [1,3,0,0,9,0,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step109158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109159⟩, step109160⟩, True.intro⟩, step109161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62885 : Forces 14 118 12 [1,3,0,0,9,0,0,8,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step32994 : Forces 14 118 11 [1,3,0,0,9,0,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step62880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62881⟩, step62882⟩, True.intro⟩, step62883⟩, step62884⟩, True.intro⟩, True.intro⟩, step62885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17571 : Forces 14 118 10 [1,3,0,0,9,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32989⟩, step32990⟩, True.intro⟩, step32991⟩, step32992⟩, True.intro⟩, True.intro⟩, step32993⟩, step32994⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
