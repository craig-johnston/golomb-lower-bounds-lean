import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32582 : Forces 14 118 11 [1,3,0,0,8,0,9,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step32583 : Forces 14 118 11 [1,3,10,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2ea9294863182108)] ?_
  decide +kernel

theorem step61470 : Forces 14 118 12 [1,3,0,10,8,0,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step61471 : Forces 14 118 12 [1,3,11,10,8,0,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step106283 : Forces 14 118 13 [1,3,0,10,8,11,9,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step106284 : Forces 14 118 13 [1,3,12,10,8,11,9,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step106285 : Forces 14 118 13 [1,3,0,10,8,11,9,6,12,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step145879 : Forces 14 118 14 [1,3,0,10,8,11,9,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145880 : Forces 14 118 14 [1,3,13,10,8,11,9,6,0,12,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step145881 : Forces 14 118 14 [1,3,0,10,8,11,9,6,13,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step145882 : Forces 14 118 14 [1,3,0,10,8,11,9,6,0,12,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106286 : Forces 14 118 13 [1,3,0,10,8,11,9,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step145879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145881⟩, True.intro⟩, step145882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106287 : Forces 14 118 13 [1,3,0,10,8,11,9,6,0,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61472 : Forces 14 118 12 [1,3,0,10,8,11,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step106283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106285⟩, step106286⟩, step106287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106288 : Forces 14 118 13 [1,3,0,10,8,0,9,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step106289 : Forces 14 118 13 [1,3,12,10,8,0,9,6,11,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step145883 : Forces 14 118 14 [1,3,0,10,8,12,9,6,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145884 : Forces 14 118 14 [1,3,13,10,8,12,9,6,11,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step145885 : Forces 14 118 14 [1,3,0,10,8,12,9,6,11,13,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step145886 : Forces 14 118 14 [1,3,0,10,8,12,9,6,11,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106290 : Forces 14 118 13 [1,3,0,10,8,12,9,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step145883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145885⟩, step145886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145887 : Forces 14 118 14 [1,3,0,10,8,0,9,6,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145888 : Forces 14 118 14 [1,3,13,10,8,0,9,6,11,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step145889 : Forces 14 118 14 [1,3,0,10,8,13,9,6,11,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145890 : Forces 14 118 14 [1,3,0,10,8,0,9,6,11,12,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step106291 : Forces 14 118 13 [1,3,0,10,8,0,9,6,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step145887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145888⟩, True.intro⟩, True.intro⟩, step145889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106292 : Forces 14 118 13 [1,3,0,10,8,0,9,6,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61473 : Forces 14 118 12 [1,3,0,10,8,0,9,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step106288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106289⟩, True.intro⟩, True.intro⟩, step106290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106291⟩, step106292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106293 : Forces 14 118 13 [1,3,0,10,8,0,9,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106294 : Forces 14 118 13 [1,3,12,10,8,0,9,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145891 : Forces 14 118 14 [1,3,0,10,8,12,9,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145892 : Forces 14 118 14 [1,3,13,10,8,12,9,6,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step145893 : Forces 14 118 14 [1,3,0,10,8,12,9,6,13,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step145894 : Forces 14 118 14 [1,3,0,10,8,12,9,6,0,11,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106295 : Forces 14 118 13 [1,3,0,10,8,12,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step145891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145893⟩, True.intro⟩, step145894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106296 : Forces 14 118 13 [1,3,0,10,8,0,9,6,12,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step145895 : Forces 14 118 14 [1,3,0,10,8,0,9,6,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145896 : Forces 14 118 14 [1,3,13,10,8,0,9,6,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step145897 : Forces 14 118 14 [1,3,0,10,8,13,9,6,0,11,12,5,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step145898 : Forces 14 118 14 [1,3,0,10,8,0,9,6,13,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step106297 : Forces 14 118 13 [1,3,0,10,8,0,9,6,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step145895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145896⟩, True.intro⟩, True.intro⟩, step145897⟩, True.intro⟩, True.intro⟩, step145898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61474 : Forces 14 118 12 [1,3,0,10,8,0,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106294⟩, True.intro⟩, True.intro⟩, step106295⟩, True.intro⟩, True.intro⟩, step106296⟩, True.intro⟩, step106297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61475 : Forces 14 118 12 [1,3,0,10,8,0,9,6,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32584 : Forces 14 118 11 [1,3,0,10,8,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61471⟩, True.intro⟩, True.intro⟩, step61472⟩, True.intro⟩, True.intro⟩, step61473⟩, step61474⟩, step61475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61476 : Forces 14 118 12 [1,3,0,0,8,10,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step61477 : Forces 14 118 12 [1,3,11,0,8,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step61478 : Forces 14 118 12 [1,3,0,11,8,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step106298 : Forces 14 118 13 [1,3,0,0,8,10,9,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step106299 : Forces 14 118 13 [1,3,12,0,8,10,9,6,11,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145899 : Forces 14 118 14 [1,3,0,12,8,10,9,6,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145900 : Forces 14 118 14 [1,3,13,12,8,10,9,6,11,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step145901 : Forces 14 118 14 [1,3,0,12,8,10,9,6,11,13,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step145902 : Forces 14 118 14 [1,3,0,12,8,10,9,6,11,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106300 : Forces 14 118 13 [1,3,0,12,8,10,9,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step145899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145901⟩, step145902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145903 : Forces 14 118 14 [1,3,0,0,8,10,9,6,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step145904 : Forces 14 118 14 [1,3,13,0,8,10,9,6,11,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step145905 : Forces 14 118 14 [1,3,0,13,8,10,9,6,11,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step145906 : Forces 14 118 14 [1,3,0,0,8,10,9,6,11,12,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step106301 : Forces 14 118 13 [1,3,0,0,8,10,9,6,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step145903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145904⟩, step145905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106302 : Forces 14 118 13 [1,3,0,0,8,10,9,6,11,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61479 : Forces 14 118 12 [1,3,0,0,8,10,9,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step106298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106299⟩, step106300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106301⟩, step106302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106303 : Forces 14 118 13 [1,3,0,0,8,10,9,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step106304 : Forces 14 118 13 [1,3,12,0,8,10,9,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145907 : Forces 14 118 14 [1,3,0,12,8,10,9,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145908 : Forces 14 118 14 [1,3,13,12,8,10,9,6,0,11,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step145909 : Forces 14 118 14 [1,3,0,12,8,10,9,6,13,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step145910 : Forces 14 118 14 [1,3,0,12,8,10,9,6,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106305 : Forces 14 118 13 [1,3,0,12,8,10,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step145907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145909⟩, True.intro⟩, step145910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106306 : Forces 14 118 13 [1,3,0,0,8,10,9,6,12,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step106307 : Forces 14 118 13 [1,3,0,0,8,10,9,6,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61480 : Forces 14 118 12 [1,3,0,0,8,10,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106304⟩, step106305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106306⟩, True.intro⟩, step106307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61481 : Forces 14 118 12 [1,3,0,0,8,10,9,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32585 : Forces 14 118 11 [1,3,0,0,8,10,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61477⟩, step61478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61479⟩, step61480⟩, step61481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61482 : Forces 14 118 12 [1,3,0,0,8,0,9,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step61483 : Forces 14 118 12 [1,3,11,0,8,0,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step106308 : Forces 14 118 13 [1,3,0,11,8,0,9,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step106309 : Forces 14 118 13 [1,3,12,11,8,0,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step145911 : Forces 14 118 14 [1,3,0,11,8,12,9,6,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145912 : Forces 14 118 14 [1,3,13,11,8,12,9,6,10,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step145913 : Forces 14 118 14 [1,3,0,11,8,12,9,6,10,13,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step145914 : Forces 14 118 14 [1,3,0,11,8,12,9,6,10,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106310 : Forces 14 118 13 [1,3,0,11,8,12,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step145911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145913⟩, step145914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145915 : Forces 14 118 14 [1,3,0,11,8,0,9,6,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145916 : Forces 14 118 14 [1,3,13,11,8,0,9,6,10,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step145917 : Forces 14 118 14 [1,3,0,11,8,13,9,6,10,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step145918 : Forces 14 118 14 [1,3,0,11,8,0,9,6,10,12,13,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step106311 : Forces 14 118 13 [1,3,0,11,8,0,9,6,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step145915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145916⟩, True.intro⟩, True.intro⟩, step145917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106312 : Forces 14 118 13 [1,3,0,11,8,0,9,6,10,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61484 : Forces 14 118 12 [1,3,0,11,8,0,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step106308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106309⟩, True.intro⟩, True.intro⟩, step106310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106311⟩, step106312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106313 : Forces 14 118 13 [1,3,0,0,8,11,9,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step106314 : Forces 14 118 13 [1,3,12,0,8,11,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step106315 : Forces 14 118 13 [1,3,0,12,8,11,9,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step106316 : Forces 14 118 13 [1,3,0,0,8,11,9,6,10,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step106317 : Forces 14 118 13 [1,3,0,0,8,11,9,6,10,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61485 : Forces 14 118 12 [1,3,0,0,8,11,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step106313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106314⟩, step106315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106316⟩, step106317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106318 : Forces 14 118 13 [1,3,0,0,8,0,9,6,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step106319 : Forces 14 118 13 [1,3,12,0,8,0,9,6,10,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step145919 : Forces 14 118 14 [1,3,0,12,8,0,9,6,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145920 : Forces 14 118 14 [1,3,13,12,8,0,9,6,10,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step145921 : Forces 14 118 14 [1,3,0,12,8,13,9,6,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145922 : Forces 14 118 14 [1,3,0,12,8,0,9,6,10,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106320 : Forces 14 118 13 [1,3,0,12,8,0,9,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step145919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145920⟩, True.intro⟩, True.intro⟩, step145921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106321 : Forces 14 118 13 [1,3,0,0,8,12,9,6,10,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step106322 : Forces 14 118 13 [1,3,0,0,8,0,9,6,10,11,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step61486 : Forces 14 118 12 [1,3,0,0,8,0,9,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step106318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106319⟩, step106320⟩, True.intro⟩, step106321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61487 : Forces 14 118 12 [1,3,0,0,8,0,9,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32586 : Forces 14 118 11 [1,3,0,0,8,0,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step61482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61483⟩, step61484⟩, True.intro⟩, step61485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61486⟩, step61487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61488 : Forces 14 118 12 [1,3,0,0,8,0,9,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step61489 : Forces 14 118 12 [1,3,11,0,8,0,9,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step106323 : Forces 14 118 13 [1,3,0,11,8,0,9,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106324 : Forces 14 118 13 [1,3,12,11,8,0,9,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145923 : Forces 14 118 14 [1,3,0,11,8,12,9,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145924 : Forces 14 118 14 [1,3,13,11,8,12,9,6,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step145925 : Forces 14 118 14 [1,3,0,11,8,12,9,6,13,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step145926 : Forces 14 118 14 [1,3,0,11,8,12,9,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106325 : Forces 14 118 13 [1,3,0,11,8,12,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step145923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145925⟩, True.intro⟩, step145926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145927 : Forces 14 118 14 [1,3,0,11,8,0,9,6,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145928 : Forces 14 118 14 [1,3,13,11,8,0,9,6,12,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step145929 : Forces 14 118 14 [1,3,0,11,8,13,9,6,12,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step145930 : Forces 14 118 14 [1,3,0,11,8,0,9,6,12,10,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106326 : Forces 14 118 13 [1,3,0,11,8,0,9,6,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step145927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145928⟩, True.intro⟩, True.intro⟩, step145929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106327 : Forces 14 118 13 [1,3,0,11,8,0,9,6,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61490 : Forces 14 118 12 [1,3,0,11,8,0,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106324⟩, True.intro⟩, True.intro⟩, step106325⟩, True.intro⟩, True.intro⟩, step106326⟩, True.intro⟩, step106327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106328 : Forces 14 118 13 [1,3,0,0,8,11,9,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step106329 : Forces 14 118 13 [1,3,12,0,8,11,9,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step106330 : Forces 14 118 13 [1,3,0,12,8,11,9,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step106331 : Forces 14 118 13 [1,3,0,0,8,11,9,6,12,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step106332 : Forces 14 118 13 [1,3,0,0,8,11,9,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61491 : Forces 14 118 12 [1,3,0,0,8,11,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106329⟩, step106330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106331⟩, True.intro⟩, step106332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106333 : Forces 14 118 13 [1,3,0,0,8,0,9,6,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step106334 : Forces 14 118 13 [1,3,12,0,8,0,9,6,11,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145931 : Forces 14 118 14 [1,3,0,12,8,0,9,6,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145932 : Forces 14 118 14 [1,3,13,12,8,0,9,6,11,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step145933 : Forces 14 118 14 [1,3,0,12,8,13,9,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145934 : Forces 14 118 14 [1,3,0,12,8,0,9,6,11,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106335 : Forces 14 118 13 [1,3,0,12,8,0,9,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step145931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145932⟩, True.intro⟩, True.intro⟩, step145933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106336 : Forces 14 118 13 [1,3,0,0,8,12,9,6,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step106337 : Forces 14 118 13 [1,3,0,0,8,0,9,6,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61492 : Forces 14 118 12 [1,3,0,0,8,0,9,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step106333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106334⟩, step106335⟩, True.intro⟩, step106336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106338 : Forces 14 118 13 [1,3,0,0,8,0,9,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step106339 : Forces 14 118 13 [1,3,12,0,8,0,9,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step145935 : Forces 14 118 14 [1,3,0,12,8,0,9,6,0,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145936 : Forces 14 118 14 [1,3,13,12,8,0,9,6,0,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step145937 : Forces 14 118 14 [1,3,0,12,8,13,9,6,0,10,11,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step145938 : Forces 14 118 14 [1,3,0,12,8,0,9,6,13,10,11,5,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step106340 : Forces 14 118 13 [1,3,0,12,8,0,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step145935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145936⟩, True.intro⟩, True.intro⟩, step145937⟩, True.intro⟩, True.intro⟩, step145938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106341 : Forces 14 118 13 [1,3,0,0,8,12,9,6,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step106342 : Forces 14 118 13 [1,3,0,0,8,0,9,6,12,10,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step61493 : Forces 14 118 12 [1,3,0,0,8,0,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step106338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106339⟩, step106340⟩, True.intro⟩, step106341⟩, True.intro⟩, True.intro⟩, step106342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32587 : Forces 14 118 11 [1,3,0,0,8,0,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step61488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61489⟩, step61490⟩, True.intro⟩, step61491⟩, True.intro⟩, True.intro⟩, step61492⟩, True.intro⟩, step61493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32588 : Forces 14 118 11 [1,3,0,0,8,0,9,6,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step17492 : Forces 14 118 10 [1,3,0,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32583⟩, step32584⟩, True.intro⟩, step32585⟩, True.intro⟩, True.intro⟩, step32586⟩, step32587⟩, step32588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32589 : Forces 14 118 11 [1,3,0,0,8,0,0,6,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step32590 : Forces 14 118 11 [1,3,10,0,8,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step61494 : Forces 14 118 12 [1,3,0,10,8,0,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step61495 : Forces 14 118 12 [1,3,11,10,8,0,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step106343 : Forces 14 118 13 [1,3,0,10,8,11,0,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step106344 : Forces 14 118 13 [1,3,12,10,8,11,0,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step106345 : Forces 14 118 13 [1,3,0,10,8,11,12,6,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106346 : Forces 14 118 13 [1,3,0,10,8,11,0,6,9,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step106347 : Forces 14 118 13 [1,3,0,10,8,11,0,6,9,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61496 : Forces 14 118 12 [1,3,0,10,8,11,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106345⟩, True.intro⟩, True.intro⟩, step106346⟩, step106347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106348 : Forces 14 118 13 [1,3,0,10,8,0,11,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step106349 : Forces 14 118 13 [1,3,12,10,8,0,11,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step145939 : Forces 14 118 14 [1,3,0,10,8,12,11,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145940 : Forces 14 118 14 [1,3,13,10,8,12,11,6,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step145941 : Forces 14 118 14 [1,3,0,10,8,12,11,6,9,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145942 : Forces 14 118 14 [1,3,0,10,8,12,11,6,9,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106350 : Forces 14 118 13 [1,3,0,10,8,12,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step145939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145941⟩, step145942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145943 : Forces 14 118 14 [1,3,0,10,8,0,11,6,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145944 : Forces 14 118 14 [1,3,13,10,8,0,11,6,9,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step145945 : Forces 14 118 14 [1,3,0,10,8,13,11,6,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145946 : Forces 14 118 14 [1,3,0,10,8,0,11,6,9,12,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step106351 : Forces 14 118 13 [1,3,0,10,8,0,11,6,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step145943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145944⟩, True.intro⟩, True.intro⟩, step145945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106352 : Forces 14 118 13 [1,3,0,10,8,0,11,6,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61497 : Forces 14 118 12 [1,3,0,10,8,0,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106349⟩, True.intro⟩, True.intro⟩, step106350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106351⟩, step106352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106353 : Forces 14 118 13 [1,3,0,10,8,0,0,6,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c8314398834518828c2),(2,p 0xd9ab513447314318824418820c2),(2,p 0xd5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step106354 : Forces 14 118 13 [1,3,12,10,8,0,0,6,9,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step106355 : Forces 14 118 13 [1,3,0,10,8,12,0,6,9,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step106356 : Forces 14 118 13 [1,3,0,10,8,0,12,6,9,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106357 : Forces 14 118 13 [1,3,0,10,8,0,0,6,9,11,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step61498 : Forces 14 118 12 [1,3,0,10,8,0,0,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step106353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106354⟩, True.intro⟩, True.intro⟩, step106355⟩, step106356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61499 : Forces 14 118 12 [1,3,0,10,8,0,0,6,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32591 : Forces 14 118 11 [1,3,0,10,8,0,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step61494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61495⟩, True.intro⟩, True.intro⟩, step61496⟩, step61497⟩, True.intro⟩, True.intro⟩, step61498⟩, step61499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61500 : Forces 14 118 12 [1,3,0,0,8,10,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step61501 : Forces 14 118 12 [1,3,11,0,8,10,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step106358 : Forces 14 118 13 [1,3,0,11,8,10,0,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step106359 : Forces 14 118 13 [1,3,12,11,8,10,0,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step106360 : Forces 14 118 13 [1,3,0,11,8,10,12,6,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106361 : Forces 14 118 13 [1,3,0,11,8,10,0,6,9,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step106362 : Forces 14 118 13 [1,3,0,11,8,10,0,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61502 : Forces 14 118 12 [1,3,0,11,8,10,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106360⟩, True.intro⟩, True.intro⟩, step106361⟩, step106362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106363 : Forces 14 118 13 [1,3,0,0,8,10,11,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step106364 : Forces 14 118 13 [1,3,12,0,8,10,11,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step145947 : Forces 14 118 14 [1,3,0,12,8,10,11,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145948 : Forces 14 118 14 [1,3,13,12,8,10,11,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145949 : Forces 14 118 14 [1,3,0,12,8,10,11,6,9,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145950 : Forces 14 118 14 [1,3,0,12,8,10,11,6,9,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106365 : Forces 14 118 13 [1,3,0,12,8,10,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step145947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145949⟩, step145950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106366 : Forces 14 118 13 [1,3,0,0,8,10,11,6,9,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step106367 : Forces 14 118 13 [1,3,0,0,8,10,11,6,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61503 : Forces 14 118 12 [1,3,0,0,8,10,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106364⟩, step106365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106366⟩, step106367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106368 : Forces 14 118 13 [1,3,0,0,8,10,0,6,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step106369 : Forces 14 118 13 [1,3,12,0,8,10,0,6,9,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step106370 : Forces 14 118 13 [1,3,0,12,8,10,0,6,9,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step106371 : Forces 14 118 13 [1,3,0,0,8,10,12,6,9,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106372 : Forces 14 118 13 [1,3,0,0,8,10,0,6,9,11,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x1524e610728f34518828c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step61504 : Forces 14 118 12 [1,3,0,0,8,10,0,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step106368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106369⟩, step106370⟩, True.intro⟩, True.intro⟩, step106371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61505 : Forces 14 118 12 [1,3,0,0,8,10,0,6,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32592 : Forces 14 118 11 [1,3,0,0,8,10,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step61500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61501⟩, step61502⟩, True.intro⟩, True.intro⟩, step61503⟩, True.intro⟩, True.intro⟩, step61504⟩, step61505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61506 : Forces 14 118 12 [1,3,0,0,8,0,10,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step61507 : Forces 14 118 12 [1,3,11,0,8,0,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step106373 : Forces 14 118 13 [1,3,0,11,8,0,10,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step106374 : Forces 14 118 13 [1,3,12,11,8,0,10,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step145951 : Forces 14 118 14 [1,3,0,11,8,12,10,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145952 : Forces 14 118 14 [1,3,13,11,8,12,10,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145953 : Forces 14 118 14 [1,3,0,11,8,12,10,6,9,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step145954 : Forces 14 118 14 [1,3,0,11,8,12,10,6,9,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106375 : Forces 14 118 13 [1,3,0,11,8,12,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step145951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145953⟩, step145954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145955 : Forces 14 118 14 [1,3,0,11,8,0,10,6,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145956 : Forces 14 118 14 [1,3,13,11,8,0,10,6,9,12,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step145957 : Forces 14 118 14 [1,3,0,11,8,13,10,6,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145958 : Forces 14 118 14 [1,3,0,11,8,0,10,6,9,12,13,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step106376 : Forces 14 118 13 [1,3,0,11,8,0,10,6,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step145955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145956⟩, True.intro⟩, True.intro⟩, step145957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106377 : Forces 14 118 13 [1,3,0,11,8,0,10,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61508 : Forces 14 118 12 [1,3,0,11,8,0,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106374⟩, True.intro⟩, True.intro⟩, step106375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106376⟩, step106377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106378 : Forces 14 118 13 [1,3,0,0,8,11,10,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step106379 : Forces 14 118 13 [1,3,12,0,8,11,10,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step145959 : Forces 14 118 14 [1,3,0,12,8,11,10,6,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145960 : Forces 14 118 14 [1,3,13,12,8,11,10,6,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step145961 : Forces 14 118 14 [1,3,0,12,8,11,10,6,9,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145962 : Forces 14 118 14 [1,3,0,12,8,11,10,6,9,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106380 : Forces 14 118 13 [1,3,0,12,8,11,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step145959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145961⟩, step145962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106381 : Forces 14 118 13 [1,3,0,0,8,11,10,6,9,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step106382 : Forces 14 118 13 [1,3,0,0,8,11,10,6,9,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61509 : Forces 14 118 12 [1,3,0,0,8,11,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step106378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106379⟩, step106380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106381⟩, step106382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106383 : Forces 14 118 13 [1,3,0,0,8,0,10,6,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step106384 : Forces 14 118 13 [1,3,12,0,8,0,10,6,9,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step106385 : Forces 14 118 13 [1,3,0,12,8,0,10,6,9,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step106386 : Forces 14 118 13 [1,3,0,0,8,12,10,6,9,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step106387 : Forces 14 118 13 [1,3,0,0,8,0,10,6,9,11,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step61510 : Forces 14 118 12 [1,3,0,0,8,0,10,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step106383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106384⟩, step106385⟩, True.intro⟩, step106386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61511 : Forces 14 118 12 [1,3,0,0,8,0,10,6,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32593 : Forces 14 118 11 [1,3,0,0,8,0,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step61506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61507⟩, step61508⟩, True.intro⟩, step61509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61510⟩, step61511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61512 : Forces 14 118 12 [1,3,0,0,8,0,0,6,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step61513 : Forces 14 118 12 [1,3,11,0,8,0,0,6,9,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step61514 : Forces 14 118 12 [1,3,0,11,8,0,0,6,9,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step61515 : Forces 14 118 12 [1,3,0,0,8,11,0,6,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step106388 : Forces 14 118 13 [1,3,0,0,8,0,11,6,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step106389 : Forces 14 118 13 [1,3,12,0,8,0,11,6,9,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step145963 : Forces 14 118 14 [1,3,0,12,8,0,11,6,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145964 : Forces 14 118 14 [1,3,13,12,8,0,11,6,9,10,0,5,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step145965 : Forces 14 118 14 [1,3,0,12,8,13,11,6,9,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145966 : Forces 14 118 14 [1,3,0,12,8,0,11,6,9,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106390 : Forces 14 118 13 [1,3,0,12,8,0,11,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step145963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145964⟩, True.intro⟩, True.intro⟩, step145965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145967 : Forces 14 118 14 [1,3,0,0,8,12,11,6,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step145968 : Forces 14 118 14 [1,3,13,0,8,12,11,6,9,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145969 : Forces 14 118 14 [1,3,0,13,8,12,11,6,9,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145970 : Forces 14 118 14 [1,3,0,0,8,12,11,6,9,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106391 : Forces 14 118 13 [1,3,0,0,8,12,11,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step145967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145968⟩, step145969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106392 : Forces 14 118 13 [1,3,0,0,8,0,11,6,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61516 : Forces 14 118 12 [1,3,0,0,8,0,11,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step106388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106389⟩, step106390⟩, True.intro⟩, step106391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61517 : Forces 14 118 12 [1,3,0,0,8,0,0,6,9,10,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step32594 : Forces 14 118 11 [1,3,0,0,8,0,0,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step61512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61513⟩, step61514⟩, True.intro⟩, step61515⟩, step61516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32595 : Forces 14 118 11 [1,3,0,0,8,0,0,6,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step17493 : Forces 14 118 10 [1,3,0,0,8,0,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step32589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32590⟩, step32591⟩, True.intro⟩, step32592⟩, step32593⟩, True.intro⟩, True.intro⟩, step32594⟩, step32595⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
