import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6536 : Forces 14 118 9 [1,3,0,5,0,6,0,0,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step6537 : Forces 14 118 9 [1,3,8,5,0,6,0,0,0,0,0,7,2] [] Required := by
  refine priced 9999 [(357,p 0xdb6db2a9473131ca40c51862883142),(714,p 0x1b6d555320e61e3148),(358,p 0x6d55533c7398314a),(357,p 0x6554d13c7398314a)] ?_
  decide +kernel

theorem step6538 : Forces 14 118 9 [1,3,0,5,8,6,0,0,0,0,0,7,2] [] Required := by
  refine priced 9999 [(690,p 0xdb6daea92730839439c834518828c2),(344,p 0xdb6baa990730839439c82c518828c2),(345,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step6539 : Forces 14 118 9 [1,3,0,5,0,6,8,0,0,0,0,7,2] [] Required := by
  refine priced 7 [(1,p 0xdb6baa4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step26677 : Forces 14 118 11 [1,3,0,5,0,6,0,8,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26678 : Forces 14 118 11 [1,3,10,5,0,6,0,8,0,0,0,7,2] [] Required := by
  refine priced 10001 [(488,p 0x6db5ca4a0890730d18a40a51852882942),(1219,p 0xdaaa9294111ce61a2948),(244,p 0x36aa64a50447398314a),(1220,p 0x2eaa64a50447398314a),(975,p 0xbaa4a52)] ?_
  decide +kernel

theorem step26679 : Forces 14 118 11 [1,3,0,5,10,6,0,8,0,0,0,7,2] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(263,p 0x6db54a4a0990730839439c82c418820c2),(264,p 0x36daa52504c839839ca2c418820c2)] ?_
  decide +kernel

theorem step49229 : Forces 14 118 12 [1,3,0,5,0,6,10,8,0,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step49230 : Forces 14 118 12 [1,3,11,5,0,6,10,8,0,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step49231 : Forces 14 118 12 [1,3,0,5,11,6,10,8,0,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step87285 : Forces 14 118 13 [1,3,0,5,0,6,10,8,11,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87286 : Forces 14 118 13 [1,3,12,5,0,6,10,8,11,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step87287 : Forces 14 118 13 [1,3,0,5,12,6,10,8,11,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step87288 : Forces 14 118 13 [1,3,0,5,0,6,10,8,11,12,0,7,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step87289 : Forces 14 118 13 [1,3,0,5,0,6,10,8,11,0,12,7,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step49232 : Forces 14 118 12 [1,3,0,5,0,6,10,8,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step87285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87286⟩, True.intro⟩, step87287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87288⟩, step87289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49233 : Forces 14 118 12 [1,3,0,5,0,6,10,8,0,11,0,7,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cb4a0524e292622414834618830c2),(555,p 0x366ad45ca4a04a4e25261e394824418820c2),(556,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step49234 : Forces 14 118 12 [1,3,0,5,0,6,10,8,0,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step26680 : Forces 14 118 11 [1,3,0,5,0,6,10,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step49229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49230⟩, True.intro⟩, step49231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49232⟩, step49233⟩, step49234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49235 : Forces 14 118 12 [1,3,0,5,0,6,0,8,10,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step49236 : Forces 14 118 12 [1,3,11,5,0,6,0,8,10,0,0,7,2] [] Required := by
  refine priced 10002 [(667,p 0x36d9aa48a520a92730f18a40c51852882942),(666,p 0x6d5294914a4131ce61a2948),(667,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step49237 : Forces 14 118 12 [1,3,0,5,11,6,0,8,10,0,0,7,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step87290 : Forces 14 118 13 [1,3,0,5,0,6,11,8,10,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87291 : Forces 14 118 13 [1,3,12,5,0,6,11,8,10,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step87292 : Forces 14 118 13 [1,3,0,5,12,6,11,8,10,0,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step87293 : Forces 14 118 13 [1,3,0,5,0,6,11,8,10,12,0,7,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step87294 : Forces 14 118 13 [1,3,0,5,0,6,11,8,10,0,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step49238 : Forces 14 118 12 [1,3,0,5,0,6,11,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step87290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87291⟩, True.intro⟩, step87292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87293⟩, step87294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49239 : Forces 14 118 12 [1,3,0,5,0,6,0,8,10,11,0,7,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0x1b356a16b49324e61e314824418820c2),(111,p 0x1b356a16b49320e61a314824418820c2),(223,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step49240 : Forces 14 118 12 [1,3,0,5,0,6,0,8,10,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step26681 : Forces 14 118 11 [1,3,0,5,0,6,0,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step49235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49236⟩, True.intro⟩, step49237⟩, True.intro⟩, step49238⟩, True.intro⟩, True.intro⟩, step49239⟩, step49240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26682 : Forces 14 118 11 [1,3,0,5,0,6,0,8,0,10,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step49241 : Forces 14 118 12 [1,3,0,5,0,6,0,8,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49242 : Forces 14 118 12 [1,3,11,5,0,6,0,8,0,0,10,7,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step49243 : Forces 14 118 12 [1,3,0,5,11,6,0,8,0,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step49244 : Forces 14 118 12 [1,3,0,5,0,6,11,8,0,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step49245 : Forces 14 118 12 [1,3,0,5,0,6,0,8,11,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step87295 : Forces 14 118 13 [1,3,0,5,0,6,0,8,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step87296 : Forces 14 118 13 [1,3,12,5,0,6,0,8,0,11,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87297 : Forces 14 118 13 [1,3,0,5,12,6,0,8,0,11,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step87298 : Forces 14 118 13 [1,3,0,5,0,6,12,8,0,11,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step87299 : Forces 14 118 13 [1,3,0,5,0,6,0,8,12,11,10,7,2] [] Required := by
  refine priced 10003 [(417,p 0x1524e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49246 : Forces 14 118 12 [1,3,0,5,0,6,0,8,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step87295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87296⟩, True.intro⟩, step87297⟩, True.intro⟩, step87298⟩, True.intro⟩, step87299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26683 : Forces 14 118 11 [1,3,0,5,0,6,0,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step49241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49242⟩, True.intro⟩, step49243⟩, True.intro⟩, step49244⟩, True.intro⟩, step49245⟩, step49246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13796 : Forces 14 118 10 [1,3,0,5,0,6,0,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step26677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26678⟩, True.intro⟩, step26679⟩, True.intro⟩, step26680⟩, True.intro⟩, step26681⟩, step26682⟩, step26683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6540 : Forces 14 118 9 [1,3,0,5,0,6,0,8,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step13796
  decide +kernel

theorem step26684 : Forces 14 118 11 [1,3,0,5,0,6,0,0,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step26685 : Forces 14 118 11 [1,3,10,5,0,6,0,0,8,0,0,7,2] [] Required := by
  refine priced 10002 [(741,p 0x6db35492aa92730f18a40c51852882942),(370,p 0xdaa52925531ce61a2948),(741,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step26686 : Forces 14 118 11 [1,3,0,5,10,6,0,0,8,0,0,7,2] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step49247 : Forces 14 118 12 [1,3,0,5,0,6,10,0,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49248 : Forces 14 118 12 [1,3,11,5,0,6,10,0,8,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step49249 : Forces 14 118 12 [1,3,0,5,11,6,10,0,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step87300 : Forces 14 118 13 [1,3,0,5,0,6,10,11,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87301 : Forces 14 118 13 [1,3,12,5,0,6,10,11,8,0,0,7,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step87302 : Forces 14 118 13 [1,3,0,5,12,6,10,11,8,0,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c3c618830c2),(1,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step87303 : Forces 14 118 13 [1,3,0,5,0,6,10,11,8,12,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a86ad22d6822414834618830c2),(833,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step87304 : Forces 14 118 13 [1,3,0,5,0,6,10,11,8,0,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step49250 : Forces 14 118 12 [1,3,0,5,0,6,10,11,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step87300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87301⟩, True.intro⟩, step87302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87303⟩, step87304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87305 : Forces 14 118 13 [1,3,0,5,0,6,10,0,8,11,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87306 : Forces 14 118 13 [1,3,12,5,0,6,10,0,8,11,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step87307 : Forces 14 118 13 [1,3,0,5,12,6,10,0,8,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step87308 : Forces 14 118 13 [1,3,0,5,0,6,10,12,8,11,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a86ad22d6822414834618830c2),(833,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step87309 : Forces 14 118 13 [1,3,0,5,0,6,10,0,8,11,12,7,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step49251 : Forces 14 118 12 [1,3,0,5,0,6,10,0,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step87305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87306⟩, True.intro⟩, step87307⟩, True.intro⟩, True.intro⟩, step87308⟩, True.intro⟩, True.intro⟩, step87309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87310 : Forces 14 118 13 [1,3,0,5,0,6,10,0,8,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87311 : Forces 14 118 13 [1,3,12,5,0,6,10,0,8,0,11,7,2] [] Required := by
  refine collision 1 4 10 13 20 ?_
  decide +kernel

theorem step87312 : Forces 14 118 13 [1,3,0,5,12,6,10,0,8,0,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step87313 : Forces 14 118 13 [1,3,0,5,0,6,10,12,8,0,11,7,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step87314 : Forces 14 118 13 [1,3,0,5,0,6,10,0,8,12,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49252 : Forces 14 118 12 [1,3,0,5,0,6,10,0,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step87310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87311⟩, True.intro⟩, step87312⟩, True.intro⟩, True.intro⟩, step87313⟩, True.intro⟩, step87314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26687 : Forces 14 118 11 [1,3,0,5,0,6,10,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step49247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49248⟩, True.intro⟩, step49249⟩, True.intro⟩, True.intro⟩, step49250⟩, True.intro⟩, step49251⟩, step49252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49253 : Forces 14 118 12 [1,3,0,5,0,6,0,10,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step49254 : Forces 14 118 12 [1,3,11,5,0,6,0,10,8,0,0,7,2] [] Required := by
  refine priced 10002 [(667,p 0x36d9aa48a520a92730f18a40c51852882942),(666,p 0x6d5294914a4131ce61a2948),(667,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step49255 : Forces 14 118 12 [1,3,0,5,11,6,0,10,8,0,0,7,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step87315 : Forces 14 118 13 [1,3,0,5,0,6,11,10,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87316 : Forces 14 118 13 [1,3,12,5,0,6,11,10,8,0,0,7,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step87317 : Forces 14 118 13 [1,3,0,5,12,6,11,10,8,0,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step87318 : Forces 14 118 13 [1,3,0,5,0,6,11,10,8,12,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a86ad22d6822414834618830c2),(833,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step87319 : Forces 14 118 13 [1,3,0,5,0,6,11,10,8,0,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step49256 : Forces 14 118 12 [1,3,0,5,0,6,11,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step87315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87316⟩, True.intro⟩, step87317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87318⟩, step87319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49257 : Forces 14 118 12 [1,3,0,5,0,6,0,10,8,11,0,7,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0x1b356a16b49324e61e314824418820c2),(111,p 0x1b356a16b49320e61a314824418820c2),(223,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step49258 : Forces 14 118 12 [1,3,0,5,0,6,0,10,8,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step26688 : Forces 14 118 11 [1,3,0,5,0,6,0,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step49253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49254⟩, True.intro⟩, step49255⟩, True.intro⟩, step49256⟩, True.intro⟩, True.intro⟩, step49257⟩, step49258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26689 : Forces 14 118 11 [1,3,0,5,0,6,0,0,8,10,0,7,2] [] Required := by
  refine priced 10000 [(185,p 0x6cd5a86ad25d528e622394834618830c2),(185,p 0x6cd5a86ad25d528e622394834518828c2),(371,p 0x6cd5a86ad25d524e61e394834518828c2),(370,p 0x6cd5a85ad255324e61e314824418820c2)] ?_
  decide +kernel

theorem step49259 : Forces 14 118 12 [1,3,0,5,0,6,0,0,8,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step49260 : Forces 14 118 12 [1,3,11,5,0,6,0,0,8,0,10,7,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step49261 : Forces 14 118 12 [1,3,0,5,11,6,0,0,8,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step49262 : Forces 14 118 12 [1,3,0,5,0,6,11,0,8,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step49263 : Forces 14 118 12 [1,3,0,5,0,6,0,11,8,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step49264 : Forces 14 118 12 [1,3,0,5,0,6,0,0,8,11,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step26690 : Forces 14 118 11 [1,3,0,5,0,6,0,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step49259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49260⟩, True.intro⟩, step49261⟩, True.intro⟩, step49262⟩, step49263⟩, True.intro⟩, step49264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13797 : Forces 14 118 10 [1,3,0,5,0,6,0,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step26684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26685⟩, True.intro⟩, step26686⟩, True.intro⟩, step26687⟩, step26688⟩, True.intro⟩, step26689⟩, step26690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6541 : Forces 14 118 9 [1,3,0,5,0,6,0,0,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step13797
  decide +kernel

theorem step6542 : Forces 14 118 9 [1,3,0,5,0,6,0,0,0,8,0,7,2] [] Required := by
  refine priced 9999 [(283,p 0xd9ab51b5d528e622414834618830c2),(94,p 0xd9ab51b5d524e622394834618830c2),(95,p 0xd9ab51b5d524e622394834518828c2),(754,p 0xd9ab51755320e61e314824418820c2),(189,p 0x2239ce)] ?_
  decide +kernel

theorem step26691 : Forces 14 118 11 [1,3,0,5,0,6,0,0,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step26692 : Forces 14 118 11 [1,3,10,5,0,6,0,0,0,0,8,7,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step26693 : Forces 14 118 11 [1,3,0,5,10,6,0,0,0,0,8,7,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step26694 : Forces 14 118 11 [1,3,0,5,0,6,10,0,0,0,8,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e394824418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step49265 : Forces 14 118 12 [1,3,0,5,0,6,0,10,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49266 : Forces 14 118 12 [1,3,11,5,0,6,0,10,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step49267 : Forces 14 118 12 [1,3,0,5,11,6,0,10,0,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step49268 : Forces 14 118 12 [1,3,0,5,0,6,11,10,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step87320 : Forces 14 118 13 [1,3,0,5,0,6,0,10,11,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87321 : Forces 14 118 13 [1,3,12,5,0,6,0,10,11,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87322 : Forces 14 118 13 [1,3,0,5,12,6,0,10,11,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133122 : Forces 14 118 14 [1,3,0,5,0,6,12,10,11,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133123 : Forces 14 118 14 [1,3,13,5,0,6,12,10,11,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133124 : Forces 14 118 14 [1,3,0,5,13,6,12,10,11,0,8,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step133125 : Forces 14 118 14 [1,3,0,5,0,6,12,10,11,13,8,7,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step87323 : Forces 14 118 13 [1,3,0,5,0,6,12,10,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step133122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133123⟩, True.intro⟩, step133124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87324 : Forces 14 118 13 [1,3,0,5,0,6,0,10,11,12,8,7,2] [] Required := by
  refine priced 10003 [(417,p 0x1524e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49269 : Forces 14 118 12 [1,3,0,5,0,6,0,10,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step87320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87321⟩, True.intro⟩, step87322⟩, True.intro⟩, step87323⟩, True.intro⟩, True.intro⟩, step87324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49270 : Forces 14 118 12 [1,3,0,5,0,6,0,10,0,11,8,7,2] [] Required := by
  refine priced 9997 [(256,p 0xd9a941524e622414834618830c2),(129,p 0xc94941320e61e394824418820c2),(512,p 0xb94941320e61e394824418820c2),(129,p 0xb94941320e61e314824418820c2),(384,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step26695 : Forces 14 118 11 [1,3,0,5,0,6,0,10,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step49265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49266⟩, True.intro⟩, step49267⟩, True.intro⟩, step49268⟩, True.intro⟩, step49269⟩, step49270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49271 : Forces 14 118 12 [1,3,0,5,0,6,0,0,10,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step49272 : Forces 14 118 12 [1,3,11,5,0,6,0,0,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step49273 : Forces 14 118 12 [1,3,0,5,11,6,0,0,10,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step49274 : Forces 14 118 12 [1,3,0,5,0,6,11,0,10,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step87325 : Forces 14 118 13 [1,3,0,5,0,6,0,11,10,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87326 : Forces 14 118 13 [1,3,12,5,0,6,0,11,10,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87327 : Forces 14 118 13 [1,3,0,5,12,6,0,11,10,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133126 : Forces 14 118 14 [1,3,0,5,0,6,12,11,10,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133127 : Forces 14 118 14 [1,3,13,5,0,6,12,11,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133128 : Forces 14 118 14 [1,3,0,5,13,6,12,11,10,0,8,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step133129 : Forces 14 118 14 [1,3,0,5,0,6,12,11,10,13,8,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step87328 : Forces 14 118 13 [1,3,0,5,0,6,12,11,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step133126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133127⟩, True.intro⟩, step133128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87329 : Forces 14 118 13 [1,3,0,5,0,6,0,11,10,12,8,7,2] [] Required := by
  refine priced 10003 [(417,p 0x1524e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49275 : Forces 14 118 12 [1,3,0,5,0,6,0,11,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step87325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87326⟩, True.intro⟩, step87327⟩, True.intro⟩, step87328⟩, True.intro⟩, True.intro⟩, step87329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49276 : Forces 14 118 12 [1,3,0,5,0,6,0,0,10,11,8,7,2] [] Required := by
  refine priced 10000 [(175,p 0x5d524e622414834518828c2),(351,p 0x5d524e622394834518828c2),(176,p 0x55324e61e39482c518828c2),(351,p 0x55320e61e314824418820c2),(175,p 0x4d320e61a314824418820c2),(176,p 0x2239ce),(175,p 0x4210)] ?_
  decide +kernel

theorem step26696 : Forces 14 118 11 [1,3,0,5,0,6,0,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step49271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49272⟩, True.intro⟩, step49273⟩, True.intro⟩, step49274⟩, step49275⟩, True.intro⟩, step49276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26697 : Forces 14 118 11 [1,3,0,5,0,6,0,0,0,10,8,7,2] [] Required := by
  refine priced 10002 [(833,p 0x1b55320e61e394824418820c2),(834,p 0x174d120e61e314824418820c2)] ?_
  decide +kernel

theorem step13798 : Forces 14 118 10 [1,3,0,5,0,6,0,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step26691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26692⟩, True.intro⟩, step26693⟩, True.intro⟩, step26694⟩, step26695⟩, step26696⟩, step26697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6543 : Forces 14 118 9 [1,3,0,5,0,6,0,0,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step13798
  decide +kernel

theorem step2957 : Forces 14 118 8 [1,3,0,5,0,6,0,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step6536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6537⟩, True.intro⟩, step6538⟩, True.intro⟩, step6539⟩, step6540⟩, step6541⟩, step6542⟩, step6543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2958 : Forces 14 118 8 [1,3,0,5,0,0,6,0,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db5ca41c9a2394834518828c2),(2,p 0x6db6d554941c89e314824418820c2),(2,p 0x1b6d54d321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2959 : Forces 14 118 8 [1,3,7,5,0,0,6,0,0,0,0,0,2] [] Required := by
  refine priced 58 [(4,p 0x36db6dae520e4d11ca40c51852882942),(2,p 0x6db6d554941c89e3148),(2,p 0x1b6d54d321071e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2960 : Forces 14 118 8 [1,3,0,5,7,0,6,0,0,0,0,0,2] [] Required := by
  refine priced 49 [(1,p 0x36db6dae520e4c8314418834518828c2),(3,p 0x36db6dae520e4c8314398834518828c2),(1,p 0x36db6aa64a0e44831439882c518828c2),(1,p 0x1b2d6b264210)] ?_
  decide +kernel

theorem step2961 : Forces 14 118 8 [1,3,0,5,0,7,6,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(59,p 0x36db6dae520e29062239483c618830c2),(119,p 0x36db6daa4a0e25062239483c618830c2),(59,p 0x36db6daa4a0e250622394834518828c2),(946,p 0x36db6baa4a0e25061e394824418820c2),(119,p 0x36db6aaa4a0e21061e314824418820c2),(118,p 0x36daeaa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step6544 : Forces 14 118 9 [1,3,0,5,0,0,6,7,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96940a49c9a2394834518828c2),(2,p 0x36db6a94940949c89e314824418820c2),(2,p 0x6db55325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6545 : Forces 14 118 9 [1,3,8,5,0,0,6,7,0,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step6546 : Forces 14 118 9 [1,3,0,5,8,0,6,7,0,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step6547 : Forces 14 118 9 [1,3,0,5,0,8,6,7,0,0,0,0,2] [] Required := by
  refine priced 9999 [(122,p 0x1b6db6cb4a0524e292622414834518828c2),(488,p 0x1b6db5ca4a04a4e252622394824418820c2),(244,p 0x1b6db54a4a04a4e25261e394824418820c2),(487,p 0xdb6daa525025271e314824418820c2),(244,p 0xdb6baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step6548 : Forces 14 118 9 [1,3,0,5,0,0,6,7,8,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0x1b6db354916a40b51c9a641482c518828c2),(606,p 0x1b6db354916a40a51c9a641482c518828c2),(76,p 0x1b6db354916a40a51c9a239482c518828c2),(530,p 0x6db5ca524896294824418820c2),(227,p 0x6cb5ac318c)] ?_
  decide +kernel

theorem step6549 : Forces 14 118 9 [1,3,0,5,0,0,6,7,0,8,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a8d96940a49c9a2394834518828c2),(1,p 0x1b6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step6550 : Forces 14 118 9 [1,3,0,5,0,0,6,7,0,0,8,0,2] [] Required := by
  refine priced 10001 [(167,p 0x1b358b36d96940b49c9a241482c518828c2),(500,p 0x1b358b36c96940a49c9a241482c518828c2),(333,p 0x1b358b36a94940949c89e314824418820c2),(333,p 0x1b358b2ea92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step13799 : Forces 14 118 10 [1,3,0,5,0,0,6,7,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step13800 : Forces 14 118 10 [1,3,9,5,0,0,6,7,0,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step13801 : Forces 14 118 10 [1,3,0,5,9,0,6,7,0,0,0,8,2] [] Required := by
  refine priced 10000 [(130,p 0x6db6cb4a0524e4c9314418834518828c2),(519,p 0x6db6cb4a0524e4c8314398834518828c2),(130,p 0x6db5ca4a0524e4c831439882c518828c2),(260,p 0x6db5ca4a04a4e44831439882c518828c2),(779,p 0x5ad6)] ?_
  decide +kernel

theorem step13802 : Forces 14 118 10 [1,3,0,5,0,9,6,7,0,0,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step13803 : Forces 14 118 10 [1,3,0,5,0,0,6,7,9,0,0,8,2] [] Required := by
  refine priced 9999 [(769,p 0x6db354916a40a51c9a241482c518828c2),(513,p 0x1b5ca52489a294824418820c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step13804 : Forces 14 118 10 [1,3,0,5,0,0,6,7,0,9,0,8,2] [] Required := by
  refine priced 10000 [(270,p 0x6cd5a8d96940b49c9a241482c518828c2),(271,p 0x6cd5a8b94940a49c9a239482c518828c2),(270,p 0x6cd5a8b94940a49c89e31482c418820c2),(540,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step49277 : Forces 14 118 12 [1,3,0,5,0,0,6,7,0,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step49278 : Forces 14 118 12 [1,3,11,5,0,0,6,7,0,0,9,8,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step49279 : Forces 14 118 12 [1,3,0,5,11,0,6,7,0,0,9,8,2] [] Required := by
  refine priced 10001 [(556,p 0x1b6cb4a0524e4c831441882c518828c2),(277,p 0x1b5ca4a04a4e4c831441882c518828c2),(278,p 0x1b5ca4a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step49280 : Forces 14 118 12 [1,3,0,5,0,11,6,7,0,0,9,8,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step49281 : Forces 14 118 12 [1,3,0,5,0,0,6,7,11,0,9,8,2] [] Required := by
  refine priced 9999 [(769,p 0x1b354916a40a51c9a241482c518828c2),(513,p 0x5ca52489a294824418820c2)] ?_
  decide +kernel

theorem step49282 : Forces 14 118 12 [1,3,0,5,0,0,6,7,0,11,9,8,2] [] Required := by
  refine priced 10001 [(541,p 0xd96940a49c9a241482c518828c2),(90,p 0xb94940a49c89e39482c518828c2),(540,p 0xa94940949c89e314824418820c2),(180,p 0xa92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step26698 : Forces 14 118 11 [1,3,0,5,0,0,6,7,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step49277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49278⟩, True.intro⟩, step49279⟩, step49280⟩, True.intro⟩, True.intro⟩, step49281⟩, step49282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13805 : Forces 14 118 10 [1,3,0,5,0,0,6,7,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step26698
  decide +kernel

theorem step6551 : Forces 14 118 9 [1,3,0,5,0,0,6,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step13799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13800⟩, True.intro⟩, step13801⟩, step13802⟩, True.intro⟩, True.intro⟩, step13803⟩, step13804⟩, step13805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2962 : Forces 14 118 8 [1,3,0,5,0,0,6,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step6544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6545⟩, True.intro⟩, step6546⟩, step6547⟩, True.intro⟩, True.intro⟩, step6548⟩, step6549⟩, step6550⟩, step6551⟩, True.intro⟩
  decide +kernel

end Pure14L118
