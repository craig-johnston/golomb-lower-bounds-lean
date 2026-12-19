import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13338 : Forces 14 118 10 [1,7,0,0,0,4,0,6,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step25290 : Forces 14 118 11 [1,7,9,0,0,4,0,6,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step25291 : Forces 14 118 11 [1,7,9,10,0,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step46939 : Forces 14 118 12 [1,7,9,0,10,4,0,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step46940 : Forces 14 118 12 [1,7,9,11,10,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step46941 : Forces 14 118 12 [1,7,9,0,10,4,11,6,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step46942 : Forces 14 118 12 [1,7,9,0,10,4,0,6,11,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step85452 : Forces 14 118 13 [1,7,9,0,10,4,0,6,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85453 : Forces 14 118 13 [1,7,9,12,10,4,0,6,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step85454 : Forces 14 118 13 [1,7,9,0,10,4,12,6,0,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step85455 : Forces 14 118 13 [1,7,9,0,10,4,0,6,12,11,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108),(370,p 0x39ce)] ?_
  decide +kernel

theorem step85456 : Forces 14 118 13 [1,7,9,0,10,4,0,6,0,11,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46943 : Forces 14 118 12 [1,7,9,0,10,4,0,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step85452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85453⟩, True.intro⟩, True.intro⟩, step85454⟩, True.intro⟩, step85455⟩, True.intro⟩, step85456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46944 : Forces 14 118 12 [1,7,9,0,10,4,0,6,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25292 : Forces 14 118 11 [1,7,9,0,10,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46940⟩, True.intro⟩, True.intro⟩, step46941⟩, True.intro⟩, step46942⟩, step46943⟩, step46944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25293 : Forces 14 118 11 [1,7,9,0,0,4,10,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step25294 : Forces 14 118 11 [1,7,9,0,0,4,0,6,10,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step46945 : Forces 14 118 12 [1,7,9,0,0,4,0,6,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step46946 : Forces 14 118 12 [1,7,9,11,0,4,0,6,0,10,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step85457 : Forces 14 118 13 [1,7,9,0,11,4,0,6,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85458 : Forces 14 118 13 [1,7,9,12,11,4,0,6,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step85459 : Forces 14 118 13 [1,7,9,0,11,4,12,6,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step85460 : Forces 14 118 13 [1,7,9,0,11,4,0,6,12,10,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108),(370,p 0x39ce)] ?_
  decide +kernel

theorem step85461 : Forces 14 118 13 [1,7,9,0,11,4,0,6,0,10,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46947 : Forces 14 118 12 [1,7,9,0,11,4,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step85457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85458⟩, True.intro⟩, True.intro⟩, step85459⟩, True.intro⟩, step85460⟩, True.intro⟩, step85461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46948 : Forces 14 118 12 [1,7,9,0,0,4,11,6,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step46949 : Forces 14 118 12 [1,7,9,0,0,4,0,6,11,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step46950 : Forces 14 118 12 [1,7,9,0,0,4,0,6,0,10,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25295 : Forces 14 118 11 [1,7,9,0,0,4,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46946⟩, step46947⟩, True.intro⟩, step46948⟩, True.intro⟩, step46949⟩, True.intro⟩, step46950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25296 : Forces 14 118 11 [1,7,9,0,0,4,0,6,0,0,10,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x36a94941320e61e68841842082102),(476,p 0x2a99294111ce61a2108),(952,p 0x55325281a2108)] ?_
  decide +kernel

theorem step13339 : Forces 14 118 10 [1,7,9,0,0,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25291⟩, step25292⟩, True.intro⟩, step25293⟩, True.intro⟩, step25294⟩, step25295⟩, step25296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25297 : Forces 14 118 11 [1,7,0,9,0,4,0,6,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25298 : Forces 14 118 11 [1,7,10,9,0,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step25299 : Forces 14 118 11 [1,7,0,9,10,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 204 [(13,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6ca4a0992730839441c834618830c2),(1,p 0x6db6ca4a0990730839439c834618830c2),(6,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step25300 : Forces 14 118 11 [1,7,0,9,0,4,10,6,0,0,0,2,3] [] Required := by
  refine priced 10002 [(108,p 0x6db6cd4a0524e29262641483c618830c2),(215,p 0x6db5ca4a04a4e25262239482c418820c2),(107,p 0x6db5ca4a04a4e252622394824418820c2),(215,p 0x6db54a4a04a4e252622394824418820c2),(645,p 0x6db54a4a04a4e25261e314824418820c2),(108,p 0x6db5494a04a4e25261e314824418820c2),(107,p 0x36daa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step46951 : Forces 14 118 12 [1,7,0,9,0,4,0,6,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step85462 : Forces 14 118 13 [1,7,11,9,0,4,0,6,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step85463 : Forces 14 118 13 [1,7,11,9,12,4,0,6,10,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step85464 : Forces 14 118 13 [1,7,11,9,0,4,12,6,10,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step85465 : Forces 14 118 13 [1,7,11,9,0,4,0,6,10,12,0,2,3] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step85466 : Forces 14 118 13 [1,7,11,9,0,4,0,6,10,0,12,2,3] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step46952 : Forces 14 118 12 [1,7,11,9,0,4,0,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step85462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85463⟩, True.intro⟩, step85464⟩, True.intro⟩, True.intro⟩, step85465⟩, step85466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46953 : Forces 14 118 12 [1,7,0,9,11,4,0,6,10,0,0,2,3] [] Required := by
  refine priced 51 [(2,p 0x36d9aa48d520a94730939449c834618830c2),(2,p 0x36d9aa48c520992730939439c834618830c2),(1,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step46954 : Forces 14 118 12 [1,7,0,9,0,4,11,6,10,0,0,2,3] [] Required := by
  refine priced 10001 [(132,p 0x36d9aa48d520528e29462649483c618830c2),(394,p 0xdb6629229482239482c418820c2),(658,p 0xdb6529229481e314824418820c2),(263,p 0x6d929491e314824418820c2)] ?_
  decide +kernel

theorem step46955 : Forces 14 118 12 [1,7,0,9,0,4,0,6,10,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x366ad435691ab41528e626414834618830c2),(1,p 0x1b356a18b49324e61e314824418820c2)] ?_
  decide +kernel

theorem step46956 : Forces 14 118 12 [1,7,0,9,0,4,0,6,10,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step25301 : Forces 14 118 11 [1,7,0,9,0,4,0,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46952⟩, True.intro⟩, step46953⟩, True.intro⟩, step46954⟩, True.intro⟩, True.intro⟩, step46955⟩, step46956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25302 : Forces 14 118 11 [1,7,0,9,0,4,0,6,0,10,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step46957 : Forces 14 118 12 [1,7,0,9,0,4,0,6,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step46958 : Forces 14 118 12 [1,7,11,9,0,4,0,6,0,0,10,2,3] [] Required := by
  refine priced 10001 [(588,p 0x6d529282641cc3c62902946),(588,p 0x6d525282241cc3462902946),(589,p 0x36a92941120e61a3148),(588,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step46959 : Forces 14 118 12 [1,7,0,9,11,4,0,6,0,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step46960 : Forces 14 118 12 [1,7,0,9,0,4,11,6,0,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step132280 : Forces 14 118 14 [1,7,0,9,0,4,0,6,11,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step160400 : Forces 14 118 15 [1,7,13,9,0,4,0,6,11,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step160401 : Forces 14 118 15 [1,7,13,9,14,4,0,6,11,0,10,2,3] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520992730839439c8),(2000,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step160402 : Forces 14 118 15 [1,7,13,9,0,4,14,6,11,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step160403 : Forces 14 118 15 [1,7,13,9,0,4,0,6,11,14,10,2,3] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step132281 : Forces 14 118 14 [1,7,13,9,0,4,0,6,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step160400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160401⟩, True.intro⟩, step160402⟩, True.intro⟩, True.intro⟩, step160403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132282 : Forces 14 118 14 [1,7,0,9,13,4,0,6,11,0,10,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step132283 : Forces 14 118 14 [1,7,0,9,0,4,13,6,11,0,10,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step132284 : Forces 14 118 14 [1,7,0,9,0,4,0,6,11,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step85467 : Forces 14 118 13 [1,7,0,9,0,4,0,6,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step132280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132281⟩, True.intro⟩, step132282⟩, True.intro⟩, step132283⟩, True.intro⟩, True.intro⟩, step132284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46961 : Forces 14 118 12 [1,7,0,9,0,4,0,6,11,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step85467
  decide +kernel

theorem step46962 : Forces 14 118 12 [1,7,0,9,0,4,0,6,0,11,10,2,3] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step25303 : Forces 14 118 11 [1,7,0,9,0,4,0,6,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step46957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46958⟩, True.intro⟩, step46959⟩, True.intro⟩, step46960⟩, True.intro⟩, step46961⟩, step46962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13340 : Forces 14 118 10 [1,7,0,9,0,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25298⟩, True.intro⟩, step25299⟩, True.intro⟩, step25300⟩, True.intro⟩, step25301⟩, step25302⟩, step25303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25304 : Forces 14 118 11 [1,7,0,0,9,4,0,6,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step46963 : Forces 14 118 12 [1,7,10,0,9,4,0,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step46964 : Forces 14 118 12 [1,7,10,11,9,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step46965 : Forces 14 118 12 [1,7,10,0,9,4,11,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step46966 : Forces 14 118 12 [1,7,10,0,9,4,0,6,11,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step46967 : Forces 14 118 12 [1,7,10,0,9,4,0,6,0,11,0,2,3] [] Required := by
  refine priced 10002 [(463,p 0x366ad46cd4a0a94730939488c41862083102),(93,p 0x366ad454a4a0990730839468a41842082102),(92,p 0x366ad454a4a0890730839468a41842082102),(556,p 0xd9ab51529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step46968 : Forces 14 118 12 [1,7,10,0,9,4,0,6,0,0,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step25305 : Forces 14 118 11 [1,7,10,0,9,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46964⟩, True.intro⟩, True.intro⟩, step46965⟩, True.intro⟩, step46966⟩, step46967⟩, step46968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25306 : Forces 14 118 11 [1,7,0,10,9,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 204 [(13,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6ca4a0992730839441c834618830c2),(1,p 0x6db6ca4a0990730839439c834618830c2),(6,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step25307 : Forces 14 118 11 [1,7,0,0,9,4,10,6,0,0,0,2,3] [] Required := by
  refine priced 9998 [(497,p 0x6db6cc4a0524e29261292913c618830c2),(221,p 0xdb6a92940d24318818c2),(718,p 0xdaea92940b1c318818c2),(111,p 0xdaa992940b1c318818c2),(166,p 0xa52818c6)] ?_
  decide +kernel

theorem step25308 : Forces 14 118 11 [1,7,0,0,9,4,0,6,10,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step25309 : Forces 14 118 11 [1,7,0,0,9,4,0,6,0,10,0,2,3] [] Required := by
  refine priced 10002 [(463,p 0x6cd5a8d9a941528e612729134618830c2),(46,p 0x6cd5a8a94941324e610728d2c418820c2),(139,p 0x6cd5a8a94941120e610728d2c418820c2),(556,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step25310 : Forces 14 118 11 [1,7,0,0,9,4,0,6,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step13341 : Forces 14 118 10 [1,7,0,0,9,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25305⟩, step25306⟩, True.intro⟩, True.intro⟩, step25307⟩, True.intro⟩, step25308⟩, step25309⟩, step25310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13342 : Forces 14 118 10 [1,7,0,0,0,4,9,6,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step25311 : Forces 14 118 11 [1,7,0,0,0,4,0,6,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step46969 : Forces 14 118 12 [1,7,10,0,0,4,0,6,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step85468 : Forces 14 118 13 [1,7,10,11,0,4,0,6,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step85469 : Forces 14 118 13 [1,7,10,11,12,4,0,6,9,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step85470 : Forces 14 118 13 [1,7,10,11,0,4,12,6,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step85471 : Forces 14 118 13 [1,7,10,11,0,4,0,6,9,12,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step85472 : Forces 14 118 13 [1,7,10,11,0,4,0,6,9,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46970 : Forces 14 118 12 [1,7,10,11,0,4,0,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step85468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85469⟩, True.intro⟩, step85470⟩, True.intro⟩, True.intro⟩, step85471⟩, step85472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46971 : Forces 14 118 12 [1,7,10,0,11,4,0,6,9,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step46972 : Forces 14 118 12 [1,7,10,0,0,4,11,6,9,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step46973 : Forces 14 118 12 [1,7,10,0,0,4,0,6,9,11,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e62678c41862083102),(555,p 0xd9ab51320e61e58841842082102)] ?_
  decide +kernel

theorem step46974 : Forces 14 118 12 [1,7,10,0,0,4,0,6,9,0,11,2,3] [] Required := by
  refine priced 16 [(2,p 0x1b294914a41320e61a68841842082102),(1,p 0x14a5111ce61a2108),(3,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step25312 : Forces 14 118 11 [1,7,10,0,0,4,0,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46970⟩, step46971⟩, True.intro⟩, step46972⟩, True.intro⟩, True.intro⟩, step46973⟩, step46974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46975 : Forces 14 118 12 [1,7,0,10,0,4,0,6,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step85473 : Forces 14 118 13 [1,7,11,10,0,4,0,6,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step85474 : Forces 14 118 13 [1,7,11,10,12,4,0,6,9,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step85475 : Forces 14 118 13 [1,7,11,10,0,4,12,6,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step85476 : Forces 14 118 13 [1,7,11,10,0,4,0,6,9,12,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step132285 : Forces 14 118 14 [1,7,11,10,0,4,0,6,9,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step132286 : Forces 14 118 14 [1,7,11,10,13,4,0,6,9,0,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step132287 : Forces 14 118 14 [1,7,11,10,0,4,13,6,9,0,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step132288 : Forces 14 118 14 [1,7,11,10,0,4,0,6,9,13,12,2,3] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step85477 : Forces 14 118 13 [1,7,11,10,0,4,0,6,9,0,12,2,3] [] Required := by
  refine splitGap ?_ step132285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132286⟩, True.intro⟩, step132287⟩, True.intro⟩, True.intro⟩, step132288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46976 : Forces 14 118 12 [1,7,11,10,0,4,0,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step85473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85474⟩, True.intro⟩, step85475⟩, True.intro⟩, True.intro⟩, step85476⟩, step85477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46977 : Forces 14 118 12 [1,7,0,10,11,4,0,6,9,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step46978 : Forces 14 118 12 [1,7,0,10,0,4,11,6,9,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step46979 : Forces 14 118 12 [1,7,0,10,0,4,0,6,9,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x366ad435691ab41528e626414834618830c2),(1,p 0x1b356a18b49324e61e314824418820c2)] ?_
  decide +kernel

theorem step85478 : Forces 14 118 13 [1,7,0,10,0,4,0,6,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step160404 : Forces 14 118 15 [1,7,12,10,0,4,0,6,9,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step160405 : Forces 14 118 15 [1,7,12,10,14,4,0,6,9,0,11,2,3] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520992730839439c8),(2000,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step160406 : Forces 14 118 15 [1,7,12,10,0,4,14,6,9,0,11,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step160407 : Forces 14 118 15 [1,7,12,10,0,4,0,6,9,14,11,2,3] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step132289 : Forces 14 118 14 [1,7,12,10,0,4,0,6,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step160404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160405⟩, True.intro⟩, step160406⟩, True.intro⟩, True.intro⟩, step160407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85479 : Forces 14 118 13 [1,7,12,10,0,4,0,6,9,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132289
  decide +kernel

theorem step85480 : Forces 14 118 13 [1,7,0,10,12,4,0,6,9,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step85481 : Forces 14 118 13 [1,7,0,10,0,4,12,6,9,0,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step85482 : Forces 14 118 13 [1,7,0,10,0,4,0,6,9,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step46980 : Forces 14 118 12 [1,7,0,10,0,4,0,6,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step85478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85479⟩, True.intro⟩, step85480⟩, True.intro⟩, step85481⟩, True.intro⟩, True.intro⟩, step85482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25313 : Forces 14 118 11 [1,7,0,10,0,4,0,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46976⟩, True.intro⟩, step46977⟩, True.intro⟩, step46978⟩, True.intro⟩, True.intro⟩, step46979⟩, step46980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25314 : Forces 14 118 11 [1,7,0,0,10,4,0,6,9,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step25315 : Forces 14 118 11 [1,7,0,0,0,4,10,6,9,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step25316 : Forces 14 118 11 [1,7,0,0,0,4,0,6,9,10,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step25317 : Forces 14 118 11 [1,7,0,0,0,4,0,6,9,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step13343 : Forces 14 118 10 [1,7,0,0,0,4,0,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25312⟩, step25313⟩, step25314⟩, True.intro⟩, step25315⟩, True.intro⟩, True.intro⟩, step25316⟩, step25317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25318 : Forces 14 118 11 [1,7,0,0,0,4,0,6,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step46981 : Forces 14 118 12 [1,7,10,0,0,4,0,6,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step46982 : Forces 14 118 12 [1,7,10,11,0,4,0,6,0,9,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step85483 : Forces 14 118 13 [1,7,10,0,11,4,0,6,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85484 : Forces 14 118 13 [1,7,10,12,11,4,0,6,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step85485 : Forces 14 118 13 [1,7,10,0,11,4,12,6,0,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step85486 : Forces 14 118 13 [1,7,10,0,11,4,0,6,12,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step85487 : Forces 14 118 13 [1,7,10,0,11,4,0,6,0,9,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46983 : Forces 14 118 12 [1,7,10,0,11,4,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step85483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85484⟩, True.intro⟩, True.intro⟩, step85485⟩, True.intro⟩, step85486⟩, True.intro⟩, step85487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46984 : Forces 14 118 12 [1,7,10,0,0,4,11,6,0,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step46985 : Forces 14 118 12 [1,7,10,0,0,4,0,6,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step46986 : Forces 14 118 12 [1,7,10,0,0,4,0,6,0,9,11,2,3] [] Required := by
  refine priced 10000 [(769,p 0xa94941320e61e68841842082102),(769,p 0x2a4a504473986962106),(770,p 0x2a4a503c73986962106),(769,p 0x992940f1ce61a2108)] ?_
  decide +kernel

theorem step25319 : Forces 14 118 11 [1,7,10,0,0,4,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46982⟩, step46983⟩, True.intro⟩, step46984⟩, True.intro⟩, step46985⟩, True.intro⟩, step46986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25320 : Forces 14 118 11 [1,7,0,10,0,4,0,6,0,9,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step25321 : Forces 14 118 11 [1,7,0,0,10,4,0,6,0,9,0,2,3] [] Required := by
  refine priced 10002 [(463,p 0x6cd5a8d9a941528e612729134618830c2),(46,p 0x6cd5a8a94941324e610728d2c418820c2),(139,p 0x6cd5a8a94941120e610728d2c418820c2),(556,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step25322 : Forces 14 118 11 [1,7,0,0,0,4,10,6,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e3cd24418820c2)] ?_
  decide +kernel

theorem step25323 : Forces 14 118 11 [1,7,0,0,0,4,0,6,10,9,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step25324 : Forces 14 118 11 [1,7,0,0,0,4,0,6,0,9,10,2,3] [] Required := by
  refine priced 10001 [(667,p 0x1929282641cc3cd24418820c2),(333,p 0x1529282641cc3cd24418820c2),(667,p 0x1529282241cc3cd24318818c2),(333,p 0x1525281e39cc34d24318818c2)] ?_
  decide +kernel

theorem step13344 : Forces 14 118 10 [1,7,0,0,0,4,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25319⟩, step25320⟩, step25321⟩, True.intro⟩, step25322⟩, True.intro⟩, step25323⟩, True.intro⟩, step25324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25325 : Forces 14 118 11 [1,7,0,0,0,4,0,6,0,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step25326 : Forces 14 118 11 [1,7,10,0,0,4,0,6,0,0,9,2,3] [] Required := by
  refine priced 10001 [(1154,p 0x36a94941120e61a68841842082102),(1538,p 0x2a99294111ce61a2108),(770,p 0xaa64a501ce71a2108),(769,p 0x152529162108)] ?_
  decide +kernel

theorem step85488 : Forces 14 118 13 [1,7,0,10,0,4,0,6,0,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step85489 : Forces 14 118 13 [1,7,12,10,0,4,0,6,0,0,9,2,3] [] Required := by
  refine priced 11 [(2,p 0x36a92941120e61a3148),(1,p 0xaa64a50447398314a),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step85490 : Forces 14 118 13 [1,7,0,10,12,4,0,6,0,0,9,2,3] [] Required := by
  refine priced 10001 [(385,p 0x1b6cd4a0a94730939441c834618830c2),(192,p 0x1b6cd4a0992730839441c834618830c2),(769,p 0x65325282241cc24318818c2)] ?_
  decide +kernel

theorem step85491 : Forces 14 118 13 [1,7,0,10,0,4,12,6,0,0,9,2,3] [] Required := by
  refine priced 10002 [(1429,p 0xdaa525025271e314824418820c2),(1428,p 0x2a992940629418c6)] ?_
  decide +kernel

theorem step132290 : Forces 14 118 14 [1,7,0,10,0,4,0,6,12,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step132291 : Forces 14 118 14 [1,7,13,10,0,4,0,6,12,0,9,2,3] [] Required := by
  refine priced 11 [(2,p 0xd94a49120e61a3148),(1,p 0x5294447398314a),(1,p 0x294a)] ?_
  decide +kernel

theorem step132292 : Forces 14 118 14 [1,7,0,10,13,4,0,6,12,0,9,2,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step132293 : Forces 14 118 14 [1,7,0,10,0,4,13,6,12,0,9,2,3] [] Required := by
  refine priced 9998 [(833,p 0x366a92294822314824418820c2),(1250,p 0xa528314a1c318818c2),(1250,p 0x14a50629418c6)] ?_
  decide +kernel

theorem step132294 : Forces 14 118 14 [1,7,0,10,0,4,0,6,12,13,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step85492 : Forces 14 118 13 [1,7,0,10,0,4,0,6,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step132290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132291⟩, True.intro⟩, step132292⟩, True.intro⟩, step132293⟩, True.intro⟩, True.intro⟩, step132294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85493 : Forces 14 118 13 [1,7,0,10,0,4,0,6,0,12,9,2,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step46987 : Forces 14 118 12 [1,7,0,10,0,4,0,6,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step85488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85489⟩, True.intro⟩, step85490⟩, True.intro⟩, step85491⟩, True.intro⟩, step85492⟩, step85493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25327 : Forces 14 118 11 [1,7,0,10,0,4,0,6,0,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step46987
  decide +kernel

theorem step25328 : Forces 14 118 11 [1,7,0,0,10,4,0,6,0,0,9,2,3] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step25329 : Forces 14 118 11 [1,7,0,0,0,4,10,6,0,0,9,2,3] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step85494 : Forces 14 118 13 [1,7,0,0,0,4,0,6,10,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step85495 : Forces 14 118 13 [1,7,12,0,0,4,0,6,10,0,9,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa41324e62268c41842082102),(2,p 0x14a5111ce61a2108),(2,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step132295 : Forces 14 118 14 [1,7,0,12,0,4,0,6,10,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step173559 : Forces 14 118 16 [1,7,13,12,0,4,0,6,10,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step184869 : Forces 14 118 18 [1,7,13,12,15,4,0,6,10,0,9,2,3] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step184870 : Forces 14 118 18 [1,7,13,12,15,4,17,6,10,0,9,2,3] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step184871 : Forces 14 118 18 [1,7,13,12,15,4,0,6,10,17,9,2,3] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step180622 : Forces 14 118 17 [1,7,13,12,15,4,0,6,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step184869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184870⟩, True.intro⟩, True.intro⟩, step184871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173560 : Forces 14 118 16 [1,7,13,12,15,4,0,6,10,0,9,2,3] [] Required := by
  refine advance 7 9 ?_ step180622
  decide +kernel

theorem step173561 : Forces 14 118 16 [1,7,13,12,0,4,15,6,10,0,9,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step173562 : Forces 14 118 16 [1,7,13,12,0,4,0,6,10,15,9,2,3] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step160408 : Forces 14 118 15 [1,7,13,12,0,4,0,6,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step173559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173560⟩, True.intro⟩, step173561⟩, True.intro⟩, True.intro⟩, step173562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132296 : Forces 14 118 14 [1,7,13,12,0,4,0,6,10,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160408
  decide +kernel

theorem step132297 : Forces 14 118 14 [1,7,0,12,13,4,0,6,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step132298 : Forces 14 118 14 [1,7,0,12,0,4,13,6,10,0,9,2,3] [] Required := by
  refine priced 9998 [(833,p 0x366a92294822314824418820c2),(1250,p 0xa528314a1c318818c2),(1250,p 0x14a50629418c6)] ?_
  decide +kernel

theorem step132299 : Forces 14 118 14 [1,7,0,12,0,4,0,6,10,13,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step85496 : Forces 14 118 13 [1,7,0,12,0,4,0,6,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step132295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132296⟩, True.intro⟩, step132297⟩, True.intro⟩, step132298⟩, True.intro⟩, True.intro⟩, step132299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85497 : Forces 14 118 13 [1,7,0,0,12,4,0,6,10,0,9,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step85498 : Forces 14 118 13 [1,7,0,0,0,4,12,6,10,0,9,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step85499 : Forces 14 118 13 [1,7,0,0,0,4,0,6,10,12,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step46988 : Forces 14 118 12 [1,7,0,0,0,4,0,6,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step85494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85495⟩, step85496⟩, step85497⟩, True.intro⟩, step85498⟩, True.intro⟩, True.intro⟩, step85499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25330 : Forces 14 118 11 [1,7,0,0,0,4,0,6,10,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step46988
  decide +kernel

theorem step25331 : Forces 14 118 11 [1,7,0,0,0,4,0,6,0,10,9,2,3] [] Required := by
  refine priced 10001 [(667,p 0x1929282641cc3cd24418820c2),(333,p 0x1529282641cc3cd24418820c2),(667,p 0x1529282241cc3cd24318818c2),(333,p 0x1525281e39cc34d24318818c2)] ?_
  decide +kernel

theorem step13345 : Forces 14 118 10 [1,7,0,0,0,4,0,6,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step25325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25326⟩, step25327⟩, step25328⟩, True.intro⟩, step25329⟩, True.intro⟩, step25330⟩, step25331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6316 : Forces 14 118 9 [1,7,0,0,0,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13339⟩, step13340⟩, step13341⟩, True.intro⟩, step13342⟩, True.intro⟩, step13343⟩, step13344⟩, step13345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2721 : Forces 14 118 8 [1,7,0,0,0,4,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6316
  decide +kernel

end Pure14L118
