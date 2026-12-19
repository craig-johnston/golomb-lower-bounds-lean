import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10220 : Forces 14 118 9 [1,4,0,0,0,6,0,7,0,3,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b2d282a49cc44f34518828c2),(2,p 0x36d9ab51529282641cc3cd24418820c2),(2,p 0xd9ab59325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10221 : Forces 14 118 9 [1,4,8,0,0,6,0,7,0,3,0,0,2] [] Required := by
  refine priced 25 [(1,p 0x1b6cd5a8d9a941528e62278c41862083102),(1,p 0x1b6cd5a8b94941520e62268a41842082102),(1,p 0x1b6cd5a8a94941120e61e58841842082102),(1,p 0x1ac60739c294a)] ?_
  decide +kernel

theorem step10222 : Forces 14 118 9 [1,4,0,8,0,6,0,7,0,3,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a8d96941524e622394834518828c2),(1,p 0x1b6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step10223 : Forces 14 118 9 [1,4,0,0,8,6,0,7,0,3,0,0,2] [] Required := by
  refine priced 10001 [(188,p 0x1b6cd5a8d9a941728e61472913c618830c2),(187,p 0x1b6cd5a8d9a941728e614728f34618830c2),(625,p 0x1b6cd5a8b94941120e610728d2c418820c2),(125,p 0x1b6cd5a8a94941120e60e728b24318818c2),(437,p 0xc63018c6)] ?_
  decide +kernel

theorem step10224 : Forces 14 118 9 [1,4,0,0,0,6,8,7,0,3,0,0,2] [] Required := by
  refine priced 9997 [(162,p 0x1b6cd5a8d9a940b49c5a4c55144718838c2),(195,p 0x1b6cd5a8b94940a49c524c44d2c418820c2),(195,p 0xdb66ad454a4a04a4e44d24418820c2),(649,p 0xdb66ad454a4a04a4e3cd24418820c2),(195,p 0xdb66ad454a4a04a4e3cb24318818c2),(65,p 0x1b5cb5a852523c91c318818c2)] ?_
  decide +kernel

theorem step10225 : Forces 14 118 9 [1,4,0,0,0,6,0,7,8,3,0,0,2] [] Required := by
  refine priced 10004 [(671,p 0x1b6cd5a86ad235682e51cc4cf34618830c2),(30,p 0x1b6cd5a86ad235682a49cc34d2c418820c2),(153,p 0xdb662d42d692a49cc34b24418820c2),(823,p 0xd63018c6)] ?_
  decide +kernel

theorem step10226 : Forces 14 118 9 [1,4,0,0,0,6,0,7,0,3,8,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b358b1ac5172d282641cc44d2c418820c2)] ?_
  decide +kernel

theorem step19373 : Forces 14 118 10 [1,4,0,0,0,6,0,7,0,3,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step69403 : Forces 14 118 12 [1,4,9,0,0,6,0,7,0,3,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step69404 : Forces 14 118 12 [1,4,9,11,0,6,0,7,0,3,0,8,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0a9273111ca40c51852882942),(1,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step115778 : Forces 14 118 13 [1,4,9,0,11,6,0,7,0,3,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step115779 : Forces 14 118 13 [1,4,9,12,11,6,0,7,0,3,0,8,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step177945 : Forces 14 118 16 [1,4,9,0,11,6,12,7,0,3,0,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177946 : Forces 14 118 16 [1,4,9,15,11,6,12,7,0,3,0,8,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step177947 : Forces 14 118 16 [1,4,9,0,11,6,12,7,15,3,0,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step177948 : Forces 14 118 16 [1,4,9,0,11,6,12,7,0,3,15,8,2] [] Required := by
  refine collision 5 8 10 13 25 ?_
  decide +kernel

theorem step169012 : Forces 14 118 15 [1,4,9,0,11,6,12,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step177945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177947⟩, True.intro⟩, step177948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151565 : Forces 14 118 14 [1,4,9,0,11,6,12,7,0,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step169012
  decide +kernel

theorem step115780 : Forces 14 118 13 [1,4,9,0,11,6,12,7,0,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step151565
  decide +kernel

theorem step115781 : Forces 14 118 13 [1,4,9,0,11,6,0,7,12,3,0,8,2] [] Required := by
  refine priced 10004 [(667,p 0x1b356a1ab48d5a0a94730939478c41862083102),(222,p 0x6ad64c73982108),(1111,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step115782 : Forces 14 118 13 [1,4,9,0,11,6,0,7,0,3,12,8,2] [] Required := by
  refine priced 10001 [(1667,p 0x2a525044839858841842082102),(833,p 0xa94941120e6122106)] ?_
  decide +kernel

theorem step69405 : Forces 14 118 12 [1,4,9,0,11,6,0,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step115778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115779⟩, True.intro⟩, True.intro⟩, step115780⟩, True.intro⟩, step115781⟩, True.intro⟩, step115782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69406 : Forces 14 118 12 [1,4,9,0,0,6,11,7,0,3,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x1b356a2e525029272268a41842082102)] ?_
  decide +kernel

theorem step69407 : Forces 14 118 12 [1,4,9,0,0,6,0,7,11,3,0,8,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step69408 : Forces 14 118 12 [1,4,9,0,0,6,0,7,0,3,11,8,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step36601 : Forces 14 118 11 [1,4,9,0,0,6,0,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step69403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69404⟩, step69405⟩, True.intro⟩, step69406⟩, True.intro⟩, step69407⟩, True.intro⟩, step69408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19374 : Forces 14 118 10 [1,4,9,0,0,6,0,7,0,3,0,8,2] [] Required := by
  refine advance 11 13 ?_ step36601
  decide +kernel

theorem step19375 : Forces 14 118 10 [1,4,0,9,0,6,0,7,0,3,0,8,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941524e622394834518828c2),(1,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step19376 : Forces 14 118 10 [1,4,0,0,9,6,0,7,0,3,0,8,2] [] Required := by
  refine priced 10001 [(465,p 0x6cd5a8d9a941528e612729134618830c2),(233,p 0x6cd5a8b94941120e610728d24418820c2),(232,p 0x6cd5a8a94941120e610728d24418820c2),(233,p 0x6cd5a8a94941120e60e728b24318818c2),(697,p 0x18c6)] ?_
  decide +kernel

theorem step19377 : Forces 14 118 10 [1,4,0,0,0,6,9,7,0,3,0,8,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8d9a940b49c524c5513c618830c2),(178,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(889,p 0x366ad454a4a04a4e3cd24418820c2),(89,p 0x1b356a2a52503cb24318818c2),(355,p 0x529418c6)] ?_
  decide +kernel

theorem step19378 : Forces 14 118 10 [1,4,0,0,0,6,0,7,9,3,0,8,2] [] Required := by
  refine priced 9999 [(145,p 0x6cd5a86ad231682a51cc4cf34518828c2),(580,p 0x6cd5a86ad22d682a49cc44f34518828c2),(289,p 0x366ad435692a49cc3cd2c418820c2),(145,p 0xe738529418c6)] ?_
  decide +kernel

theorem step19379 : Forces 14 118 10 [1,4,0,0,0,6,0,7,0,3,9,8,2] [] Required := by
  refine priced 7 [(1,p 0x172d282641cc44d2c418820c2)] ?_
  decide +kernel

theorem step10227 : Forces 14 118 9 [1,4,0,0,0,6,0,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step19373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19374⟩, step19375⟩, step19376⟩, True.intro⟩, step19377⟩, True.intro⟩, step19378⟩, True.intro⟩, step19379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4361 : Forces 14 118 8 [1,4,0,0,0,6,0,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step10220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10221⟩, step10222⟩, step10223⟩, True.intro⟩, step10224⟩, True.intro⟩, step10225⟩, True.intro⟩, step10226⟩, step10227⟩, True.intro⟩
  decide +kernel

theorem step4362 : Forces 14 118 8 [1,4,0,0,0,6,0,0,7,3,0,0,2] [] Required := by
  refine priced 10000 [(70,p 0x36d9ab50d5a4dae51cc54f34518828c2),(775,p 0x36d9ab50d5a4baa49cc44f34518828c2),(141,p 0x36d9ab50d5a4aaa49cc3cb24418820c2),(70,p 0x1b2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step4363 : Forces 14 118 8 [1,4,0,0,0,6,0,0,0,3,7,0,2] [] Required := by
  refine priced 10002 [(435,p 0x366b16358a36baa49cc44f34518828c2),(145,p 0x366b16358a2eaa641cc44d24418820c2),(362,p 0x366b16358a2eaa641cc3cd24418820c2),(72,p 0x366b16358a2eaa241cc3cd24418820c2),(145,p 0x366b16358a2aaa241cc3cd24418820c2),(145,p 0x366b16358a2aaa241cc3cd24318818c2),(73,p 0x366b16358a2a9a239cc34924318818c2),(145,p 0x366b16358a2a9a239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
