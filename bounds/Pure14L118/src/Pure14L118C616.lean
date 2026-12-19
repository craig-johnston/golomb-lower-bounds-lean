import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18457 : Forces 14 118 10 [1,7,0,0,0,3,0,5,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step34724 : Forces 14 118 11 [1,7,9,0,0,3,0,5,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step34725 : Forces 14 118 11 [1,7,9,10,0,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step66188 : Forces 14 118 12 [1,7,9,0,10,3,0,5,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step66189 : Forces 14 118 12 [1,7,9,11,10,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step66190 : Forces 14 118 12 [1,7,9,0,10,3,11,5,0,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step66191 : Forces 14 118 12 [1,7,9,0,10,3,0,5,11,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step112841 : Forces 14 118 13 [1,7,9,0,10,3,0,5,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112842 : Forces 14 118 13 [1,7,9,12,10,3,0,5,0,11,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step112843 : Forces 14 118 13 [1,7,9,0,10,3,12,5,0,11,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step112844 : Forces 14 118 13 [1,7,9,0,10,3,0,5,12,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step112845 : Forces 14 118 13 [1,7,9,0,10,3,0,5,0,11,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step66192 : Forces 14 118 12 [1,7,9,0,10,3,0,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step112841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112842⟩, True.intro⟩, True.intro⟩, step112843⟩, True.intro⟩, step112844⟩, True.intro⟩, step112845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66193 : Forces 14 118 12 [1,7,9,0,10,3,0,5,0,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34726 : Forces 14 118 11 [1,7,9,0,10,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step66188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66189⟩, True.intro⟩, True.intro⟩, step66190⟩, True.intro⟩, step66191⟩, step66192⟩, step66193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34727 : Forces 14 118 11 [1,7,9,0,0,3,10,5,0,0,0,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x36daa525025271e68841842082102),(476,p 0x1b55325281a2108),(952,p 0x55325281a2108)] ?_
  decide +kernel

theorem step66194 : Forces 14 118 12 [1,7,9,0,0,3,0,5,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step112846 : Forces 14 118 13 [1,7,9,11,0,3,0,5,10,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step112847 : Forces 14 118 13 [1,7,9,11,12,3,0,5,10,0,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step112848 : Forces 14 118 13 [1,7,9,11,0,3,12,5,10,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step112849 : Forces 14 118 13 [1,7,9,11,0,3,0,5,10,12,0,4,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step112850 : Forces 14 118 13 [1,7,9,11,0,3,0,5,10,0,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step66195 : Forces 14 118 12 [1,7,9,11,0,3,0,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step112846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112847⟩, True.intro⟩, step112848⟩, True.intro⟩, True.intro⟩, step112849⟩, step112850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66196 : Forces 14 118 12 [1,7,9,0,11,3,0,5,10,0,0,4,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a94730939488c41862083102),(666,p 0x3652943c73982108)] ?_
  decide +kernel

theorem step66197 : Forces 14 118 12 [1,7,9,0,0,3,11,5,10,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step66198 : Forces 14 118 12 [1,7,9,0,0,3,0,5,10,11,0,4,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e62678c41862083102),(527,p 0x1b356a16b49324e61e68841842082102)] ?_
  decide +kernel

theorem step66199 : Forces 14 118 12 [1,7,9,0,0,3,0,5,10,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34728 : Forces 14 118 11 [1,7,9,0,0,3,0,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step66194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66195⟩, step66196⟩, True.intro⟩, step66197⟩, True.intro⟩, True.intro⟩, step66198⟩, step66199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66200 : Forces 14 118 12 [1,7,9,0,0,3,0,5,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step66201 : Forces 14 118 12 [1,7,9,11,0,3,0,5,0,10,0,4,2] [] Required := by
  refine priced 4999 [(185,p 0x366ad46cd4a0a9473111ca40c51862883142),(93,p 0xd9ab51529282649cc4462903146),(370,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step112851 : Forces 14 118 13 [1,7,9,0,11,3,0,5,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112852 : Forces 14 118 13 [1,7,9,12,11,3,0,5,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step112853 : Forces 14 118 13 [1,7,9,0,11,3,12,5,0,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step112854 : Forces 14 118 13 [1,7,9,0,11,3,0,5,12,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step112855 : Forces 14 118 13 [1,7,9,0,11,3,0,5,0,10,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step66202 : Forces 14 118 12 [1,7,9,0,11,3,0,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step112851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112852⟩, True.intro⟩, True.intro⟩, step112853⟩, True.intro⟩, step112854⟩, True.intro⟩, step112855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66203 : Forces 14 118 12 [1,7,9,0,0,3,11,5,0,10,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step66204 : Forces 14 118 12 [1,7,9,0,0,3,0,5,11,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step66205 : Forces 14 118 12 [1,7,9,0,0,3,0,5,0,10,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34729 : Forces 14 118 11 [1,7,9,0,0,3,0,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step66200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66201⟩, step66202⟩, True.intro⟩, step66203⟩, True.intro⟩, step66204⟩, True.intro⟩, step66205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34730 : Forces 14 118 11 [1,7,9,0,0,3,0,5,0,0,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step18458 : Forces 14 118 10 [1,7,9,0,0,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34725⟩, step34726⟩, True.intro⟩, step34727⟩, True.intro⟩, step34728⟩, step34729⟩, step34730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34731 : Forces 14 118 11 [1,7,0,9,0,3,0,5,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step34732 : Forces 14 118 11 [1,7,10,9,0,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 9999 [(270,p 0x6db6cd4a0a94731320a40c51862883142),(406,p 0xdb6a94941320e61a3148),(135,p 0xdb2a94941320e61a3148),(405,p 0xdb2a94941120e61a3148),(541,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step34733 : Forces 14 118 11 [1,7,0,9,10,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 10003 [(208,p 0x6db6cd4a0a94730939449c834618830c2),(521,p 0x6db6cb4a0992730839441c834618830c2),(209,p 0x6db5ca4a0992730839439c824418820c2)] ?_
  decide +kernel

theorem step34734 : Forces 14 118 11 [1,7,0,9,0,3,10,5,0,0,0,4,2] [] Required := by
  refine priced 9999 [(58,p 0x6db6cb4a0524e29262649483c718838c2),(527,p 0x6db5ca4a04a4e252622394824418820c2),(117,p 0x6db54a4a04a4e252622394824418820c2),(760,p 0x36daa525025271e314824418820c2),(117,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step66206 : Forces 14 118 12 [1,7,0,9,0,3,0,5,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112856 : Forces 14 118 13 [1,7,11,9,0,3,0,5,10,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step112857 : Forces 14 118 13 [1,7,11,9,12,3,0,5,10,0,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step112858 : Forces 14 118 13 [1,7,11,9,0,3,12,5,10,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step112859 : Forces 14 118 13 [1,7,11,9,0,3,0,5,10,12,0,4,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step112860 : Forces 14 118 13 [1,7,11,9,0,3,0,5,10,0,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step66207 : Forces 14 118 12 [1,7,11,9,0,3,0,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step112856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112857⟩, True.intro⟩, step112858⟩, True.intro⟩, True.intro⟩, step112859⟩, step112860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66208 : Forces 14 118 12 [1,7,0,9,11,3,0,5,10,0,0,4,2] [] Required := by
  refine priced 5002 [(238,p 0x36d9aa48d520a94730939449c83c618830c2),(159,p 0x36d9aa48b520992730839439c834618830c2)] ?_
  decide +kernel

theorem step66209 : Forces 14 118 12 [1,7,0,9,0,3,11,5,10,0,0,4,2] [] Required := by
  refine priced 9998 [(333,p 0x36d9aa48d520528e294626414834618830c2),(584,p 0xdb65a9229481e314824418820c2),(416,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step66210 : Forces 14 118 12 [1,7,0,9,0,3,0,5,10,11,0,4,2] [] Required := by
  refine priced 42 [(2,p 0x366ad435691ab41528e622414834618830c2),(2,p 0x1b356a16b49324e61e314824418820c2),(1,p 0xd96b51120e61a314824418820c2)] ?_
  decide +kernel

theorem step66211 : Forces 14 118 12 [1,7,0,9,0,3,0,5,10,0,11,4,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step34735 : Forces 14 118 11 [1,7,0,9,0,3,0,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step66206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66207⟩, True.intro⟩, step66208⟩, True.intro⟩, step66209⟩, True.intro⟩, True.intro⟩, step66210⟩, step66211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34736 : Forces 14 118 11 [1,7,0,9,0,3,0,5,0,10,0,4,2] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d96941528e622394834618830c2),(256,p 0x6cd5a8b94941320e61e314824418820c2),(513,p 0x6cd5a8a94941320e61e314824418820c2),(128,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step66212 : Forces 14 118 12 [1,7,0,9,0,3,0,5,0,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step66213 : Forces 14 118 12 [1,7,11,9,0,3,0,5,0,0,10,4,2] [] Required := by
  refine priced 10000 [(833,p 0x36a94941120e61a3148),(1667,p 0x2ea92941120e61a3148)] ?_
  decide +kernel

theorem step66214 : Forces 14 118 12 [1,7,0,9,11,3,0,5,0,0,10,4,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step66215 : Forces 14 118 12 [1,7,0,9,0,3,11,5,0,0,10,4,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step66216 : Forces 14 118 12 [1,7,0,9,0,3,0,5,11,0,10,4,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step66217 : Forces 14 118 12 [1,7,0,9,0,3,0,5,0,11,10,4,2] [] Required := by
  refine priced 9996 [(333,p 0xd9a941528e626414834618830c2),(334,p 0xb94941320e61e314824418820c2),(333,p 0xa94941320e61e314824418820c2),(333,p 0xa94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34737 : Forces 14 118 11 [1,7,0,9,0,3,0,5,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step66212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66213⟩, True.intro⟩, step66214⟩, True.intro⟩, step66215⟩, True.intro⟩, step66216⟩, step66217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18459 : Forces 14 118 10 [1,7,0,9,0,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34732⟩, True.intro⟩, step34733⟩, True.intro⟩, step34734⟩, True.intro⟩, step34735⟩, step34736⟩, step34737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34738 : Forces 14 118 11 [1,7,0,0,9,3,0,5,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step66218 : Forces 14 118 12 [1,7,10,0,9,3,0,5,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step66219 : Forces 14 118 12 [1,7,10,11,9,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step66220 : Forces 14 118 12 [1,7,10,0,9,3,11,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(75,p 0x36db66a50292714930a49488e41862083102),(301,p 0x36dae5250292712930949478c41852082902),(902,p 0x36daa525025271a2906),(527,p 0x6d55494a02908)] ?_
  decide +kernel

theorem step66221 : Forces 14 118 12 [1,7,10,0,9,3,0,5,11,0,0,4,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a94730939488c41862083102),(666,p 0x3652943c73982108)] ?_
  decide +kernel

theorem step66222 : Forces 14 118 12 [1,7,10,0,9,3,0,5,0,11,0,4,2] [] Required := by
  refine priced 84 [(1,p 0x366ad46cd4a0a94730939488e41862083102),(3,p 0x366ad46cd4a0a94730939488c41862083102),(1,p 0x366ad454a4a0890730839468a41842082102),(5,p 0xd9ab51529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step66223 : Forces 14 118 12 [1,7,10,0,9,3,0,5,0,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34739 : Forces 14 118 11 [1,7,10,0,9,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step66218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66219⟩, True.intro⟩, True.intro⟩, step66220⟩, True.intro⟩, step66221⟩, step66222⟩, step66223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34740 : Forces 14 118 11 [1,7,0,10,9,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 10003 [(208,p 0x6db6cd4a0a94730939449c834618830c2),(521,p 0x6db6cb4a0992730839441c834618830c2),(209,p 0x6db5ca4a0992730839439c824418820c2)] ?_
  decide +kernel

theorem step34741 : Forces 14 118 11 [1,7,0,0,9,3,10,5,0,0,0,4,2] [] Required := by
  refine priced 10006 [(556,p 0x6db6cb4a0524e252612929134618830c2),(1111,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step34742 : Forces 14 118 11 [1,7,0,0,9,3,0,5,10,0,0,4,2] [] Required := by
  refine priced 9997 [(60,p 0x6db35491aa41528e612729334618830c2),(119,p 0x6db35491aa41528e612729134618830c2),(416,p 0x6db35491aa41528e612728f34618830c2),(119,p 0x6db354916a41324e612728f34618830c2),(476,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step34743 : Forces 14 118 11 [1,7,0,0,9,3,0,5,0,10,0,4,2] [] Required := by
  refine priced 9997 [(298,p 0x6cd5a8d9a941528e61272913c618830c2),(178,p 0x6cd5a8d9a941528e612728f34618830c2),(119,p 0x6cd5a8a94941120e610728d2c418820c2),(595,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step34744 : Forces 14 118 11 [1,7,0,0,9,3,0,5,0,0,10,4,2] [] Required := by
  refine priced 9999 [(526,p 0x36d9a941524e612729134618830c2),(527,p 0x36a92941120e60e728d24318818c2),(526,p 0x154c94a078e73091c318818c2)] ?_
  decide +kernel

theorem step18460 : Forces 14 118 10 [1,7,0,0,9,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34739⟩, step34740⟩, True.intro⟩, True.intro⟩, step34741⟩, True.intro⟩, step34742⟩, step34743⟩, step34744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18461 : Forces 14 118 10 [1,7,0,0,0,3,9,5,0,0,0,4,2] [] Required := by
  refine priced 10003 [(133,p 0xdb6d96940a49c524c4d13c618830c2),(399,p 0xdb6b94940a49c524c44f24418820c2),(199,p 0xdb6a94940949c4a4c44f24418820c2),(365,p 0x6db54a4a04a4e3cd24418820c2),(200,p 0x6db5494a04a4e3cd24418820c2),(432,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step34745 : Forces 14 118 11 [1,7,0,0,0,3,0,5,9,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step66224 : Forces 14 118 12 [1,7,10,0,0,3,0,5,9,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step112861 : Forces 14 118 13 [1,7,10,11,0,3,0,5,9,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step112862 : Forces 14 118 13 [1,7,10,11,12,3,0,5,9,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step112863 : Forces 14 118 13 [1,7,10,11,0,3,12,5,9,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step112864 : Forces 14 118 13 [1,7,10,11,0,3,0,5,9,12,0,4,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step112865 : Forces 14 118 13 [1,7,10,11,0,3,0,5,9,0,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step66225 : Forces 14 118 12 [1,7,10,11,0,3,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step112861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112862⟩, True.intro⟩, step112863⟩, True.intro⟩, True.intro⟩, step112864⟩, step112865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66226 : Forces 14 118 12 [1,7,10,0,11,3,0,5,9,0,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step66227 : Forces 14 118 12 [1,7,10,0,0,3,11,5,9,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step66228 : Forces 14 118 12 [1,7,10,0,0,3,0,5,9,11,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x366ad435691ab41528e62278c41862083102),(1,p 0x1b356a1ab49528e62268c41842082102)] ?_
  decide +kernel

theorem step66229 : Forces 14 118 12 [1,7,10,0,0,3,0,5,9,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34746 : Forces 14 118 11 [1,7,10,0,0,3,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step66224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66225⟩, step66226⟩, True.intro⟩, step66227⟩, True.intro⟩, True.intro⟩, step66228⟩, step66229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66230 : Forces 14 118 12 [1,7,0,10,0,3,0,5,9,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112866 : Forces 14 118 13 [1,7,11,10,0,3,0,5,9,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step112867 : Forces 14 118 13 [1,7,11,10,12,3,0,5,9,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step112868 : Forces 14 118 13 [1,7,11,10,0,3,12,5,9,0,0,4,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step112869 : Forces 14 118 13 [1,7,11,10,0,3,0,5,9,12,0,4,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step112870 : Forces 14 118 13 [1,7,11,10,0,3,0,5,9,0,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step66231 : Forces 14 118 12 [1,7,11,10,0,3,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step112866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112867⟩, True.intro⟩, step112868⟩, True.intro⟩, True.intro⟩, step112869⟩, step112870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66232 : Forces 14 118 12 [1,7,0,10,11,3,0,5,9,0,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step66233 : Forces 14 118 12 [1,7,0,10,0,3,11,5,9,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step66234 : Forces 14 118 12 [1,7,0,10,0,3,0,5,9,11,0,4,2] [] Required := by
  refine priced 42 [(2,p 0x366ad435691ab41528e622414834618830c2),(2,p 0x1b356a16b49324e61e314824418820c2),(1,p 0xd96b51120e61a314824418820c2)] ?_
  decide +kernel

theorem step112871 : Forces 14 118 13 [1,7,0,10,0,3,0,5,9,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step150332 : Forces 14 118 14 [1,7,12,10,0,3,0,5,9,0,11,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step150333 : Forces 14 118 14 [1,7,12,10,13,3,0,5,9,0,11,4,2] [] Required := by
  refine priced 9997 [(769,p 0xd9aa48d520a92730939441c8),(257,p 0x39ce)] ?_
  decide +kernel

theorem step150334 : Forces 14 118 14 [1,7,12,10,0,3,13,5,9,0,11,4,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step150335 : Forces 14 118 14 [1,7,12,10,0,3,0,5,9,13,11,4,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step112872 : Forces 14 118 13 [1,7,12,10,0,3,0,5,9,0,11,4,2] [] Required := by
  refine splitGap ?_ step150332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150333⟩, True.intro⟩, step150334⟩, True.intro⟩, True.intro⟩, step150335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112873 : Forces 14 118 13 [1,7,0,10,12,3,0,5,9,0,11,4,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112874 : Forces 14 118 13 [1,7,0,10,0,3,12,5,9,0,11,4,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step112875 : Forces 14 118 13 [1,7,0,10,0,3,0,5,9,12,11,4,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step66235 : Forces 14 118 12 [1,7,0,10,0,3,0,5,9,0,11,4,2] [] Required := by
  refine splitGap ?_ step112871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112872⟩, True.intro⟩, step112873⟩, True.intro⟩, step112874⟩, True.intro⟩, True.intro⟩, step112875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34747 : Forces 14 118 11 [1,7,0,10,0,3,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step66230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66231⟩, True.intro⟩, step66232⟩, True.intro⟩, step66233⟩, True.intro⟩, True.intro⟩, step66234⟩, step66235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34748 : Forces 14 118 11 [1,7,0,0,10,3,0,5,9,0,0,4,2] [] Required := by
  refine priced 9997 [(60,p 0x6db35491aa41528e612729334618830c2),(119,p 0x6db35491aa41528e612729134618830c2),(416,p 0x6db35491aa41528e612728f34618830c2),(119,p 0x6db354916a41324e612728f34618830c2),(476,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step34749 : Forces 14 118 11 [1,7,0,0,0,3,10,5,9,0,0,4,2] [] Required := by
  refine priced 10000 [(215,p 0x6db35491aa40b51c5a8c5533c718838c2),(215,p 0x1b6cb524529044d24418820c2),(753,p 0x1b6ca52452903cd24418820c2),(322,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step34750 : Forces 14 118 11 [1,7,0,0,0,3,0,5,9,10,0,4,2] [] Required := by
  refine priced 9998 [(567,p 0x6cd5a86ad235682a51cc4cf34618830c2),(103,p 0x6cd5a86ad22d682a49cc3cd24418820c2),(206,p 0x366ad42d692a49cc3cd24418820c2),(103,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step34751 : Forces 14 118 11 [1,7,0,0,0,3,0,5,9,0,10,4,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step18462 : Forces 14 118 10 [1,7,0,0,0,3,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step34745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34746⟩, step34747⟩, step34748⟩, True.intro⟩, step34749⟩, True.intro⟩, True.intro⟩, step34750⟩, step34751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34752 : Forces 14 118 11 [1,7,0,0,0,3,0,5,0,9,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step66236 : Forces 14 118 12 [1,7,10,0,0,3,0,5,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step66237 : Forces 14 118 12 [1,7,10,11,0,3,0,5,0,9,0,4,2] [] Required := by
  refine priced 4999 [(185,p 0x366ad46cd4a0a9473111ca40c51862883142),(93,p 0xd9ab51529282649cc4462903146),(370,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step66238 : Forces 14 118 12 [1,7,10,0,11,3,0,5,0,9,0,4,2] [] Required := by
  refine priced 42 [(2,p 0x366ad46cd4a0a94730939488c41862083102),(1,p 0x366ad454a4a0890730839468841842082102),(2,p 0xd9ab51529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step66239 : Forces 14 118 12 [1,7,10,0,0,3,11,5,0,9,0,4,2] [] Required := by
  refine priced 9999 [(208,p 0x366ad46cd4a0524e29262a88e41862083102),(209,p 0x366ad454a4a0524e29262268a41842082102),(833,p 0x1b356a2a525025271e68841842082102),(417,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step66240 : Forces 14 118 12 [1,7,10,0,0,3,0,5,11,9,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x366ad435691ab41528e62278c41862083102),(1,p 0x1b356a1ab49528e62268c41842082102)] ?_
  decide +kernel

theorem step66241 : Forces 14 118 12 [1,7,10,0,0,3,0,5,0,9,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34753 : Forces 14 118 11 [1,7,10,0,0,3,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step66236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66237⟩, step66238⟩, True.intro⟩, step66239⟩, True.intro⟩, step66240⟩, True.intro⟩, step66241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34754 : Forces 14 118 11 [1,7,0,10,0,3,0,5,0,9,0,4,2] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d96941528e622394834618830c2),(256,p 0x6cd5a8b94941320e61e314824418820c2),(513,p 0x6cd5a8a94941320e61e314824418820c2),(128,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34755 : Forces 14 118 11 [1,7,0,0,10,3,0,5,0,9,0,4,2] [] Required := by
  refine priced 9997 [(298,p 0x6cd5a8d9a941528e61272913c618830c2),(178,p 0x6cd5a8d9a941528e612728f34618830c2),(119,p 0x6cd5a8a94941120e610728d2c418820c2),(595,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step34756 : Forces 14 118 11 [1,7,0,0,0,3,10,5,0,9,0,4,2] [] Required := by
  refine priced 9998 [(96,p 0x6cd5a8d96940a49c524c4d134618830c2),(385,p 0x6cd5a8b94940a49c524c44d24418820c2),(961,p 0x366ad454a4a04a4e44d24418820c2),(96,p 0x366ad454a4a04a4e3cd24418820c2)] ?_
  decide +kernel

theorem step34757 : Forces 14 118 11 [1,7,0,0,0,3,0,5,10,9,0,4,2] [] Required := by
  refine priced 9998 [(567,p 0x6cd5a86ad235682a51cc4cf34618830c2),(103,p 0x6cd5a86ad22d682a49cc3cd24418820c2),(206,p 0x366ad42d692a49cc3cd24418820c2),(103,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step34758 : Forces 14 118 11 [1,7,0,0,0,3,0,5,0,9,10,4,2] [] Required := by
  refine priced 9999 [(789,p 0x1729282241cc3cd24418820c2),(790,p 0x1729282241cc3cd24318818c2),(263,p 0x1729282241cc34d24318818c2),(263,p 0x1525282241cc34d24318818c2)] ?_
  decide +kernel

theorem step18463 : Forces 14 118 10 [1,7,0,0,0,3,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step34752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34753⟩, step34754⟩, step34755⟩, True.intro⟩, step34756⟩, True.intro⟩, step34757⟩, True.intro⟩, step34758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34759 : Forces 14 118 11 [1,7,0,0,0,3,0,5,0,0,9,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step34760 : Forces 14 118 11 [1,7,10,0,0,3,0,5,0,0,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x36a94941120e61a68841842082102),(1,p 0xba64a504473986922106),(1,p 0x2a992940f1ce61a2108),(1,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step66242 : Forces 14 118 12 [1,7,0,10,0,3,0,5,0,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step66243 : Forces 14 118 12 [1,7,11,10,0,3,0,5,0,0,9,4,2] [] Required := by
  refine priced 10000 [(833,p 0x36a94941120e61a3148),(1667,p 0x2ea92941120e61a3148)] ?_
  decide +kernel

theorem step66244 : Forces 14 118 12 [1,7,0,10,11,3,0,5,0,0,9,4,2] [] Required := by
  refine priced 10003 [(132,p 0x1b6cd4a0a94730939441c834618830c2),(526,p 0x1b6cc4a0a92730939441c834618830c2),(263,p 0xdaa4a5044839839ca24418820c2),(132,p 0xcaa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step66245 : Forces 14 118 12 [1,7,0,10,0,3,11,5,0,0,9,4,2] [] Required := by
  refine priced 10002 [(833,p 0x1b5ca4a04a4e252622394824418820c2),(834,p 0x1b5494a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step112876 : Forces 14 118 13 [1,7,0,10,0,3,0,5,11,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step168105 : Forces 14 118 15 [1,7,12,10,0,3,0,5,11,0,9,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step168106 : Forces 14 118 15 [1,7,12,10,14,3,0,5,11,0,9,4,2] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520992730839439c8),(2000,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step168107 : Forces 14 118 15 [1,7,12,10,0,3,14,5,11,0,9,4,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step168108 : Forces 14 118 15 [1,7,12,10,0,3,0,5,11,14,9,4,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step150336 : Forces 14 118 14 [1,7,12,10,0,3,0,5,11,0,9,4,2] [] Required := by
  refine splitGap ?_ step168105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168106⟩, True.intro⟩, step168107⟩, True.intro⟩, True.intro⟩, step168108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112877 : Forces 14 118 13 [1,7,12,10,0,3,0,5,11,0,9,4,2] [] Required := by
  refine advance 10 12 ?_ step150336
  decide +kernel

theorem step112878 : Forces 14 118 13 [1,7,0,10,12,3,0,5,11,0,9,4,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112879 : Forces 14 118 13 [1,7,0,10,0,3,12,5,11,0,9,4,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112880 : Forces 14 118 13 [1,7,0,10,0,3,0,5,11,12,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step66246 : Forces 14 118 12 [1,7,0,10,0,3,0,5,11,0,9,4,2] [] Required := by
  refine splitGap ?_ step112876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112877⟩, True.intro⟩, step112878⟩, True.intro⟩, step112879⟩, True.intro⟩, True.intro⟩, step112880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66247 : Forces 14 118 12 [1,7,0,10,0,3,0,5,0,11,9,4,2] [] Required := by
  refine priced 9996 [(333,p 0xd9a941528e626414834618830c2),(334,p 0xb94941320e61e314824418820c2),(333,p 0xa94941320e61e314824418820c2),(333,p 0xa94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34761 : Forces 14 118 11 [1,7,0,10,0,3,0,5,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step66242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66243⟩, True.intro⟩, step66244⟩, True.intro⟩, step66245⟩, True.intro⟩, step66246⟩, step66247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34762 : Forces 14 118 11 [1,7,0,0,10,3,0,5,0,0,9,4,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step34763 : Forces 14 118 11 [1,7,0,0,0,3,10,5,0,0,9,4,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step34764 : Forces 14 118 11 [1,7,0,0,0,3,0,5,10,0,9,4,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step34765 : Forces 14 118 11 [1,7,0,0,0,3,0,5,0,10,9,4,2] [] Required := by
  refine priced 9999 [(789,p 0x1729282241cc3cd24418820c2),(790,p 0x1729282241cc3cd24318818c2),(263,p 0x1729282241cc34d24318818c2),(263,p 0x1525282241cc34d24318818c2)] ?_
  decide +kernel

theorem step18464 : Forces 14 118 10 [1,7,0,0,0,3,0,5,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step34759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34760⟩, step34761⟩, step34762⟩, True.intro⟩, step34763⟩, True.intro⟩, step34764⟩, step34765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9277 : Forces 14 118 9 [1,7,0,0,0,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step18457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18458⟩, step18459⟩, step18460⟩, True.intro⟩, step18461⟩, True.intro⟩, step18462⟩, step18463⟩, step18464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3874 : Forces 14 118 8 [1,7,0,0,0,3,0,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step9277
  decide +kernel

end Pure14L118
