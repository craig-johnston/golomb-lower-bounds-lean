import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32995 : Forces 14 118 11 [1,3,0,0,0,9,0,8,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step32996 : Forces 14 118 11 [1,3,10,0,0,9,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step62886 : Forces 14 118 12 [1,3,0,10,0,9,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step62887 : Forces 14 118 12 [1,3,11,10,0,9,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step109163 : Forces 14 118 13 [1,3,0,10,11,9,0,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step109164 : Forces 14 118 13 [1,3,12,10,11,9,0,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x36d9aa48c520a92730939439c8),(715,p 0x6d529492239cc)] ?_
  decide +kernel

theorem step109165 : Forces 14 118 13 [1,3,0,10,11,9,12,8,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step109166 : Forces 14 118 13 [1,3,0,10,11,9,0,8,6,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step148287 : Forces 14 118 14 [1,3,0,10,11,9,0,8,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step148288 : Forces 14 118 14 [1,3,13,10,11,9,0,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step148289 : Forces 14 118 14 [1,3,0,10,11,9,13,8,6,0,12,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148290 : Forces 14 118 14 [1,3,0,10,11,9,0,8,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step109167 : Forces 14 118 13 [1,3,0,10,11,9,0,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step148287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148289⟩, True.intro⟩, True.intro⟩, step148290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62888 : Forces 14 118 12 [1,3,0,10,11,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109165⟩, True.intro⟩, True.intro⟩, step109166⟩, step109167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109168 : Forces 14 118 13 [1,3,0,10,0,9,11,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step109169 : Forces 14 118 13 [1,3,12,10,0,9,11,8,6,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step148291 : Forces 14 118 14 [1,3,0,10,12,9,11,8,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step148292 : Forces 14 118 14 [1,3,13,10,12,9,11,8,6,0,0,5,2] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40b51c528c),(833,p 0xdaa5292)] ?_
  decide +kernel

theorem step148293 : Forces 14 118 14 [1,3,0,10,12,9,11,8,6,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step148294 : Forces 14 118 14 [1,3,0,10,12,9,11,8,6,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109170 : Forces 14 118 13 [1,3,0,10,12,9,11,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148293⟩, step148294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148295 : Forces 14 118 14 [1,3,0,10,0,9,11,8,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148296 : Forces 14 118 14 [1,3,13,10,0,9,11,8,6,12,0,5,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step148297 : Forces 14 118 14 [1,3,0,10,13,9,11,8,6,12,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step148298 : Forces 14 118 14 [1,3,0,10,0,9,11,8,6,12,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109171 : Forces 14 118 13 [1,3,0,10,0,9,11,8,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step148295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148296⟩, True.intro⟩, step148297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109172 : Forces 14 118 13 [1,3,0,10,0,9,11,8,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62889 : Forces 14 118 12 [1,3,0,10,0,9,11,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109169⟩, True.intro⟩, step109170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109171⟩, step109172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109173 : Forces 14 118 13 [1,3,0,10,0,9,0,8,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step109174 : Forces 14 118 13 [1,3,12,10,0,9,0,8,6,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step109175 : Forces 14 118 13 [1,3,0,10,12,9,0,8,6,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step148299 : Forces 14 118 14 [1,3,0,10,0,9,12,8,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148300 : Forces 14 118 14 [1,3,13,10,0,9,12,8,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step148301 : Forces 14 118 14 [1,3,0,10,13,9,12,8,6,11,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step148302 : Forces 14 118 14 [1,3,0,10,0,9,12,8,6,11,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step109176 : Forces 14 118 13 [1,3,0,10,0,9,12,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step148299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148300⟩, True.intro⟩, step148301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109177 : Forces 14 118 13 [1,3,0,10,0,9,0,8,6,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62890 : Forces 14 118 12 [1,3,0,10,0,9,0,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step109173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109174⟩, True.intro⟩, step109175⟩, True.intro⟩, step109176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109178 : Forces 14 118 13 [1,3,0,10,0,9,0,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step109179 : Forces 14 118 13 [1,3,12,10,0,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step148303 : Forces 14 118 14 [1,3,0,10,12,9,0,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step148304 : Forces 14 118 14 [1,3,13,10,12,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148305 : Forces 14 118 14 [1,3,0,10,12,9,13,8,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step148306 : Forces 14 118 14 [1,3,0,10,12,9,0,8,6,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step109180 : Forces 14 118 13 [1,3,0,10,12,9,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148305⟩, True.intro⟩, True.intro⟩, step148306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148307 : Forces 14 118 14 [1,3,0,10,0,9,12,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step148308 : Forces 14 118 14 [1,3,13,10,0,9,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step177112 : Forces 14 118 16 [1,3,0,10,13,9,12,8,6,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177113 : Forces 14 118 16 [1,3,15,10,13,9,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step177114 : Forces 14 118 16 [1,3,0,10,13,9,12,8,6,15,11,5,2] [] Required := by
  refine collision 6 9 9 11 26 ?_
  decide +kernel

theorem step167084 : Forces 14 118 15 [1,3,0,10,13,9,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step177112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148309 : Forces 14 118 14 [1,3,0,10,13,9,12,8,6,0,11,5,2] [] Required := by
  refine advance 7 9 ?_ step167084
  decide +kernel

theorem step148310 : Forces 14 118 14 [1,3,0,10,0,9,12,8,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step109181 : Forces 14 118 13 [1,3,0,10,0,9,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148308⟩, True.intro⟩, step148309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109182 : Forces 14 118 13 [1,3,0,10,0,9,0,8,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62891 : Forces 14 118 12 [1,3,0,10,0,9,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step109178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109179⟩, True.intro⟩, step109180⟩, True.intro⟩, step109181⟩, True.intro⟩, True.intro⟩, step109182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32997 : Forces 14 118 11 [1,3,0,10,0,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62887⟩, True.intro⟩, step62888⟩, True.intro⟩, step62889⟩, True.intro⟩, True.intro⟩, step62890⟩, step62891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62892 : Forces 14 118 12 [1,3,0,0,10,9,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step62893 : Forces 14 118 12 [1,3,11,0,10,9,0,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step109183 : Forces 14 118 13 [1,3,0,11,10,9,0,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step109184 : Forces 14 118 13 [1,3,12,11,10,9,0,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x36d9aa48c520a92730939439c8),(715,p 0x6d529492239cc)] ?_
  decide +kernel

theorem step109185 : Forces 14 118 13 [1,3,0,11,10,9,12,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step109186 : Forces 14 118 13 [1,3,0,11,10,9,0,8,6,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step109187 : Forces 14 118 13 [1,3,0,11,10,9,0,8,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62894 : Forces 14 118 12 [1,3,0,11,10,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109185⟩, True.intro⟩, True.intro⟩, step109186⟩, step109187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62895 : Forces 14 118 12 [1,3,0,0,10,9,11,8,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step62896 : Forces 14 118 12 [1,3,0,0,10,9,0,8,6,11,0,5,2] [] Required := by
  refine priced 49 [(3,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x366ad435691ab41528e612728d2c518828c2),(1,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step109188 : Forces 14 118 13 [1,3,0,0,10,9,0,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step109189 : Forces 14 118 13 [1,3,12,0,10,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step148311 : Forces 14 118 14 [1,3,0,12,10,9,0,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step148312 : Forces 14 118 14 [1,3,13,12,10,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148313 : Forces 14 118 14 [1,3,0,12,10,9,13,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step148314 : Forces 14 118 14 [1,3,0,12,10,9,0,8,6,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step109190 : Forces 14 118 13 [1,3,0,12,10,9,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148313⟩, True.intro⟩, True.intro⟩, step148314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148315 : Forces 14 118 14 [1,3,0,0,10,9,12,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step148316 : Forces 14 118 14 [1,3,13,0,10,9,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step177115 : Forces 14 118 16 [1,3,0,13,10,9,12,8,6,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177116 : Forces 14 118 16 [1,3,15,13,10,9,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step177117 : Forces 14 118 16 [1,3,0,13,10,9,12,8,6,15,11,5,2] [] Required := by
  refine collision 4 7 9 12 31 ?_
  decide +kernel

theorem step167085 : Forces 14 118 15 [1,3,0,13,10,9,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step177115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148317 : Forces 14 118 14 [1,3,0,13,10,9,12,8,6,0,11,5,2] [] Required := by
  refine advance 7 9 ?_ step167085
  decide +kernel

theorem step148318 : Forces 14 118 14 [1,3,0,0,10,9,12,8,6,13,11,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step109191 : Forces 14 118 13 [1,3,0,0,10,9,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148316⟩, step148317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109192 : Forces 14 118 13 [1,3,0,0,10,9,0,8,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62897 : Forces 14 118 12 [1,3,0,0,10,9,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step109188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109189⟩, step109190⟩, True.intro⟩, True.intro⟩, step109191⟩, True.intro⟩, True.intro⟩, step109192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32998 : Forces 14 118 11 [1,3,0,0,10,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62893⟩, step62894⟩, True.intro⟩, True.intro⟩, step62895⟩, True.intro⟩, True.intro⟩, step62896⟩, step62897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62898 : Forces 14 118 12 [1,3,0,0,0,9,10,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step62899 : Forces 14 118 12 [1,3,11,0,0,9,10,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step109193 : Forces 14 118 13 [1,3,0,11,0,9,10,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step109194 : Forces 14 118 13 [1,3,12,11,0,9,10,8,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step148319 : Forces 14 118 14 [1,3,0,11,12,9,10,8,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step148320 : Forces 14 118 14 [1,3,13,11,12,9,10,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step148321 : Forces 14 118 14 [1,3,0,11,12,9,10,8,6,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148322 : Forces 14 118 14 [1,3,0,11,12,9,10,8,6,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step109195 : Forces 14 118 13 [1,3,0,11,12,9,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148321⟩, step148322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109196 : Forces 14 118 13 [1,3,0,11,0,9,10,8,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step109197 : Forces 14 118 13 [1,3,0,11,0,9,10,8,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62900 : Forces 14 118 12 [1,3,0,11,0,9,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109194⟩, True.intro⟩, step109195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109196⟩, step109197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109198 : Forces 14 118 13 [1,3,0,0,11,9,10,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step109199 : Forces 14 118 13 [1,3,12,0,11,9,10,8,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step148323 : Forces 14 118 14 [1,3,0,12,11,9,10,8,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step148324 : Forces 14 118 14 [1,3,13,12,11,9,10,8,6,0,0,5,2] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40b51c528c),(833,p 0xdaa5292)] ?_
  decide +kernel

theorem step148325 : Forces 14 118 14 [1,3,0,12,11,9,10,8,6,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148326 : Forces 14 118 14 [1,3,0,12,11,9,10,8,6,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step109200 : Forces 14 118 13 [1,3,0,12,11,9,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148325⟩, step148326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109201 : Forces 14 118 13 [1,3,0,0,11,9,10,8,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step109202 : Forces 14 118 13 [1,3,0,0,11,9,10,8,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62901 : Forces 14 118 12 [1,3,0,0,11,9,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109199⟩, step109200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109201⟩, step109202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109203 : Forces 14 118 13 [1,3,0,0,0,9,10,8,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step109204 : Forces 14 118 13 [1,3,12,0,0,9,10,8,6,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step148327 : Forces 14 118 14 [1,3,0,12,0,9,10,8,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148328 : Forces 14 118 14 [1,3,13,12,0,9,10,8,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step148329 : Forces 14 118 14 [1,3,0,12,13,9,10,8,6,11,0,5,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step148330 : Forces 14 118 14 [1,3,0,12,0,9,10,8,6,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step109205 : Forces 14 118 13 [1,3,0,12,0,9,10,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step148327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148328⟩, True.intro⟩, step148329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109206 : Forces 14 118 13 [1,3,0,0,12,9,10,8,6,11,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0x6cd5a86ad2356816b39134618830c2),(702,p 0x366ad4356918b40f2c518828c2),(527,p 0x91c318818c2)] ?_
  decide +kernel

theorem step109207 : Forces 14 118 13 [1,3,0,0,0,9,10,8,6,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62902 : Forces 14 118 12 [1,3,0,0,0,9,10,8,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step109203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109204⟩, step109205⟩, step109206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62903 : Forces 14 118 12 [1,3,0,0,0,9,10,8,6,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step32999 : Forces 14 118 11 [1,3,0,0,0,9,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62899⟩, step62900⟩, step62901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62902⟩, step62903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62904 : Forces 14 118 12 [1,3,0,0,0,9,0,8,6,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step62905 : Forces 14 118 12 [1,3,11,0,0,9,0,8,6,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step109208 : Forces 14 118 13 [1,3,0,11,0,9,0,8,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step109209 : Forces 14 118 13 [1,3,12,11,0,9,0,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step109210 : Forces 14 118 13 [1,3,0,11,12,9,0,8,6,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step148331 : Forces 14 118 14 [1,3,0,11,0,9,12,8,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148332 : Forces 14 118 14 [1,3,13,11,0,9,12,8,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148333 : Forces 14 118 14 [1,3,0,11,13,9,12,8,6,10,0,5,2] [] Required := by
  refine collision 3 5 7 10 24 ?_
  decide +kernel

theorem step148334 : Forces 14 118 14 [1,3,0,11,0,9,12,8,6,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step109211 : Forces 14 118 13 [1,3,0,11,0,9,12,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step148331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148332⟩, True.intro⟩, step148333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109212 : Forces 14 118 13 [1,3,0,11,0,9,0,8,6,10,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62906 : Forces 14 118 12 [1,3,0,11,0,9,0,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step109208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109209⟩, True.intro⟩, step109210⟩, True.intro⟩, step109211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62907 : Forces 14 118 12 [1,3,0,0,11,9,0,8,6,10,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435691ab41528e612728f34618830c2),(454,p 0x366ad4356916b41524e610728d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step109213 : Forces 14 118 13 [1,3,0,0,0,9,11,8,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step109214 : Forces 14 118 13 [1,3,12,0,0,9,11,8,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step148335 : Forces 14 118 14 [1,3,0,12,0,9,11,8,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148336 : Forces 14 118 14 [1,3,13,12,0,9,11,8,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148337 : Forces 14 118 14 [1,3,0,12,13,9,11,8,6,10,0,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step148338 : Forces 14 118 14 [1,3,0,12,0,9,11,8,6,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109215 : Forces 14 118 13 [1,3,0,12,0,9,11,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step148335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148336⟩, True.intro⟩, step148337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109216 : Forces 14 118 13 [1,3,0,0,12,9,11,8,6,10,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0x6cd5a86ad2356816b39134618830c2),(702,p 0x366ad4356918b40f2c518828c2),(527,p 0x91c318818c2)] ?_
  decide +kernel

theorem step109217 : Forces 14 118 13 [1,3,0,0,0,9,11,8,6,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62908 : Forces 14 118 12 [1,3,0,0,0,9,11,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step109213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109214⟩, step109215⟩, step109216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62909 : Forces 14 118 12 [1,3,0,0,0,9,0,8,6,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step33000 : Forces 14 118 11 [1,3,0,0,0,9,0,8,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step62904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62905⟩, step62906⟩, step62907⟩, True.intro⟩, step62908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62910 : Forces 14 118 12 [1,3,0,0,0,9,0,8,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step62911 : Forces 14 118 12 [1,3,11,0,0,9,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step109218 : Forces 14 118 13 [1,3,0,11,0,9,0,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step109219 : Forces 14 118 13 [1,3,12,11,0,9,0,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step148339 : Forces 14 118 14 [1,3,0,11,12,9,0,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step148340 : Forces 14 118 14 [1,3,13,11,12,9,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step148341 : Forces 14 118 14 [1,3,0,11,12,9,13,8,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step148342 : Forces 14 118 14 [1,3,0,11,12,9,0,8,6,13,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step109220 : Forces 14 118 13 [1,3,0,11,12,9,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148341⟩, True.intro⟩, True.intro⟩, step148342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148343 : Forces 14 118 14 [1,3,0,11,0,9,12,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step148344 : Forces 14 118 14 [1,3,13,11,0,9,12,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182871 : Forces 14 118 17 [1,3,0,11,13,9,12,8,6,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182872 : Forces 14 118 17 [1,3,16,11,13,9,12,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182873 : Forces 14 118 17 [1,3,0,11,13,9,12,8,6,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step177118 : Forces 14 118 16 [1,3,0,11,13,9,12,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step182871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167086 : Forces 14 118 15 [1,3,0,11,13,9,12,8,6,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step177118
  decide +kernel

theorem step148345 : Forces 14 118 14 [1,3,0,11,13,9,12,8,6,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step167086
  decide +kernel

theorem step148346 : Forces 14 118 14 [1,3,0,11,0,9,12,8,6,13,10,5,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step109221 : Forces 14 118 13 [1,3,0,11,0,9,12,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148344⟩, True.intro⟩, step148345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109222 : Forces 14 118 13 [1,3,0,11,0,9,0,8,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62912 : Forces 14 118 12 [1,3,0,11,0,9,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step109218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109219⟩, True.intro⟩, step109220⟩, True.intro⟩, step109221⟩, True.intro⟩, True.intro⟩, step109222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109223 : Forces 14 118 13 [1,3,0,0,11,9,0,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step109224 : Forces 14 118 13 [1,3,12,0,11,9,0,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step148347 : Forces 14 118 14 [1,3,0,12,11,9,0,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step148348 : Forces 14 118 14 [1,3,13,12,11,9,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182874 : Forces 14 118 17 [1,3,0,12,11,9,13,8,6,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182875 : Forces 14 118 17 [1,3,16,12,11,9,13,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step182876 : Forces 14 118 17 [1,3,0,12,11,9,13,8,6,16,10,5,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step177119 : Forces 14 118 16 [1,3,0,12,11,9,13,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step182874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167087 : Forces 14 118 15 [1,3,0,12,11,9,13,8,6,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step177119
  decide +kernel

theorem step148349 : Forces 14 118 14 [1,3,0,12,11,9,13,8,6,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step167087
  decide +kernel

theorem step148350 : Forces 14 118 14 [1,3,0,12,11,9,0,8,6,13,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step109225 : Forces 14 118 13 [1,3,0,12,11,9,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148349⟩, True.intro⟩, True.intro⟩, step148350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109226 : Forces 14 118 13 [1,3,0,0,11,9,12,8,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step109227 : Forces 14 118 13 [1,3,0,0,11,9,0,8,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step62913 : Forces 14 118 12 [1,3,0,0,11,9,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step109223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109224⟩, step109225⟩, True.intro⟩, True.intro⟩, step109226⟩, True.intro⟩, True.intro⟩, step109227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109228 : Forces 14 118 13 [1,3,0,0,0,9,11,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step109229 : Forces 14 118 13 [1,3,12,0,0,9,11,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step148351 : Forces 14 118 14 [1,3,0,12,0,9,11,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step148352 : Forces 14 118 14 [1,3,13,12,0,9,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step148353 : Forces 14 118 14 [1,3,0,12,13,9,11,8,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step148354 : Forces 14 118 14 [1,3,0,12,0,9,11,8,6,13,10,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step109230 : Forces 14 118 13 [1,3,0,12,0,9,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148352⟩, True.intro⟩, step148353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148355 : Forces 14 118 14 [1,3,0,0,12,9,11,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step148356 : Forces 14 118 14 [1,3,13,0,12,9,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step148357 : Forces 14 118 14 [1,3,0,13,12,9,11,8,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step148358 : Forces 14 118 14 [1,3,0,0,12,9,11,8,6,13,10,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step109231 : Forces 14 118 13 [1,3,0,0,12,9,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step148355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148356⟩, step148357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109232 : Forces 14 118 13 [1,3,0,0,0,9,11,8,6,12,10,5,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step62914 : Forces 14 118 12 [1,3,0,0,0,9,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step109228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109229⟩, step109230⟩, step109231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62915 : Forces 14 118 12 [1,3,0,0,0,9,0,8,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step33001 : Forces 14 118 11 [1,3,0,0,0,9,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step62910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62911⟩, step62912⟩, step62913⟩, True.intro⟩, step62914⟩, True.intro⟩, True.intro⟩, step62915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17572 : Forces 14 118 10 [1,3,0,0,0,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32996⟩, step32997⟩, step32998⟩, True.intro⟩, step32999⟩, True.intro⟩, True.intro⟩, step33000⟩, step33001⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
