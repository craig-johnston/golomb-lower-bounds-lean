import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31807 : Forces 13 101 9 [1,3,0,5,0,0,0,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step31808 : Forces 13 101 9 [1,3,8,5,0,0,0,6,0,7,0,2] [] Required := by
  refine priced 9999 [(251,p 0x64c5a8c9894154d118a40c51862882942),(171,p 0x64c5a8c9894134d118a40c51862882942),(251,p 0x64c5a8c94941344f14a40a51852882942),(164,p 0x3262d46494a09a278a520528c2944),(178,p 0xc98b51525282689e2948),(105,p 0xc98b51525282289a2948),(171,p 0x3262d45494a08a2314a),(181,p 0x3262d45494a089e314a),(101,p 0x3262d44c94a089e314a),(4,p 0xc98b5094a489e314a),(177,p 0xc96b5094a489e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

theorem step67460 : Forces 13 101 10 [1,3,0,5,8,0,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67461 : Forces 13 101 10 [1,3,9,5,8,0,0,6,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step67462 : Forces 13 101 10 [1,3,0,5,8,9,0,6,0,7,0,2] [] Required := by
  refine priced 33 [(2,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step123368 : Forces 13 101 11 [1,3,0,5,8,0,9,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123369 : Forces 13 101 11 [1,3,10,5,8,0,9,6,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step123370 : Forces 13 101 11 [1,3,0,5,8,10,9,6,0,7,0,2] [] Required := by
  refine priced 9996 [(345,p 0x64c5a8c98940a49c4a4c34518828c2),(345,p 0x64c5a8c94940a49c4a4c34518828c2),(344,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step123371 : Forces 13 101 11 [1,3,0,5,8,0,9,6,10,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step197003 : Forces 13 101 12 [1,3,0,5,8,0,9,6,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step197004 : Forces 13 101 12 [1,3,11,5,8,0,9,6,0,7,10,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step197005 : Forces 13 101 12 [1,3,0,5,8,11,9,6,0,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step197006 : Forces 13 101 12 [1,3,0,5,8,0,9,6,11,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123372 : Forces 13 101 11 [1,3,0,5,8,0,9,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step197003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197004⟩, True.intro⟩, True.intro⟩, step197005⟩, True.intro⟩, True.intro⟩, step197006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67463 : Forces 13 101 10 [1,3,0,5,8,0,9,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step123368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123369⟩, True.intro⟩, True.intro⟩, step123370⟩, True.intro⟩, True.intro⟩, step123371⟩, True.intro⟩, step123372⟩, True.intro⟩
  decide +kernel

theorem step67464 : Forces 13 101 10 [1,3,0,5,8,0,0,6,9,7,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step123373 : Forces 13 101 11 [1,3,0,5,8,0,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step123374 : Forces 13 101 11 [1,3,10,5,8,0,0,6,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step123375 : Forces 13 101 11 [1,3,0,5,8,10,0,6,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step123376 : Forces 13 101 11 [1,3,0,5,8,0,10,6,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step123377 : Forces 13 101 11 [1,3,0,5,8,0,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step67465 : Forces 13 101 10 [1,3,0,5,8,0,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step123373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123374⟩, True.intro⟩, True.intro⟩, step123375⟩, step123376⟩, True.intro⟩, step123377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31809 : Forces 13 101 9 [1,3,0,5,8,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step67460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67461⟩, True.intro⟩, True.intro⟩, step67462⟩, step67463⟩, True.intro⟩, step67464⟩, True.intro⟩, step67465⟩, True.intro⟩
  decide +kernel

theorem step67466 : Forces 13 101 10 [1,3,0,5,0,8,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67467 : Forces 13 101 10 [1,3,9,5,0,8,0,6,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0a9473111ca40c51862883142),(357,p 0x64c5a8a94941320e61a2948),(1429,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step123378 : Forces 13 101 11 [1,3,0,5,9,8,0,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123379 : Forces 13 101 11 [1,3,10,5,9,8,0,6,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step123380 : Forces 13 101 11 [1,3,0,5,9,8,10,6,0,7,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step123381 : Forces 13 101 11 [1,3,0,5,9,8,0,6,10,7,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step123382 : Forces 13 101 11 [1,3,0,5,9,8,0,6,0,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step67468 : Forces 13 101 10 [1,3,0,5,9,8,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step123378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123380⟩, True.intro⟩, step123381⟩, True.intro⟩, step123382⟩, True.intro⟩
  decide +kernel

theorem step123383 : Forces 13 101 11 [1,3,0,5,0,8,9,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123384 : Forces 13 101 11 [1,3,10,5,0,8,9,6,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step123385 : Forces 13 101 11 [1,3,0,5,10,8,9,6,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step123386 : Forces 13 101 11 [1,3,0,5,0,8,9,6,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step123387 : Forces 13 101 11 [1,3,0,5,0,8,9,6,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step67469 : Forces 13 101 10 [1,3,0,5,0,8,9,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step123383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123384⟩, True.intro⟩, step123385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123386⟩, True.intro⟩, step123387⟩, True.intro⟩
  decide +kernel

theorem step67470 : Forces 13 101 10 [1,3,0,5,0,8,0,6,9,7,0,2] [] Required := by
  refine priced 10000 [(114,p 0x3262d4316918b41524e622394834518828c2),(568,p 0x3262d4316918b41524e62239482c518828c2),(113,p 0x3262d4316918b41524e61e31482c518828c2),(455,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step123388 : Forces 13 101 11 [1,3,0,5,0,8,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123389 : Forces 13 101 11 [1,3,10,5,0,8,0,6,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step123390 : Forces 13 101 11 [1,3,0,5,10,8,0,6,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step123391 : Forces 13 101 11 [1,3,0,5,0,8,10,6,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step123392 : Forces 13 101 11 [1,3,0,5,0,8,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step67471 : Forces 13 101 10 [1,3,0,5,0,8,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step123388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123389⟩, True.intro⟩, step123390⟩, True.intro⟩, step123391⟩, True.intro⟩, step123392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31810 : Forces 13 101 9 [1,3,0,5,0,8,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step67466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67467⟩, True.intro⟩, step67468⟩, True.intro⟩, step67469⟩, True.intro⟩, step67470⟩, True.intro⟩, step67471⟩, True.intro⟩
  decide +kernel

theorem step67472 : Forces 13 101 10 [1,3,0,5,0,0,8,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step67473 : Forces 13 101 10 [1,3,9,5,0,0,8,6,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step67474 : Forces 13 101 10 [1,3,0,5,9,0,8,6,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step123393 : Forces 13 101 11 [1,3,0,5,0,9,8,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123394 : Forces 13 101 11 [1,3,10,5,0,9,8,6,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step197007 : Forces 13 101 12 [1,3,0,5,10,9,8,6,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step197008 : Forces 13 101 12 [1,3,11,5,10,9,8,6,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step197009 : Forces 13 101 12 [1,3,0,5,10,9,8,6,11,7,0,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step286409 : Forces 13 101 13 [1,3,0,5,10,9,8,6,0,7,11,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step286410 : Forces 13 101 13 [1,3,12,5,10,9,8,6,0,7,11,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286411 : Forces 13 101 13 [1,3,0,5,10,9,8,6,12,7,11,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step197010 : Forces 13 101 12 [1,3,0,5,10,9,8,6,0,7,11,2] [] Required := by
  refine splitGap ?_ step286409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123395 : Forces 13 101 11 [1,3,0,5,10,9,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step197007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197009⟩, True.intro⟩, step197010⟩, True.intro⟩
  decide +kernel

theorem step123396 : Forces 13 101 11 [1,3,0,5,0,9,8,6,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step123397 : Forces 13 101 11 [1,3,0,5,0,9,8,6,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step67475 : Forces 13 101 10 [1,3,0,5,0,9,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step123393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123394⟩, True.intro⟩, step123395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123396⟩, True.intro⟩, step123397⟩, True.intro⟩
  decide +kernel

theorem step67476 : Forces 13 101 10 [1,3,0,5,0,0,8,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step123398 : Forces 13 101 11 [1,3,0,5,0,0,8,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step123399 : Forces 13 101 11 [1,3,10,5,0,0,8,6,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step286412 : Forces 13 101 13 [1,3,0,5,10,0,8,6,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286413 : Forces 13 101 13 [1,3,12,5,10,0,8,6,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step366973 : Forces 13 101 14 [1,3,0,5,10,12,8,6,0,7,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step366974 : Forces 13 101 14 [1,3,13,5,10,12,8,6,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step366975 : Forces 13 101 14 [1,3,0,5,10,12,8,6,13,7,9,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step286414 : Forces 13 101 13 [1,3,0,5,10,12,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step366973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286415 : Forces 13 101 13 [1,3,0,5,10,0,8,6,12,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step197011 : Forces 13 101 12 [1,3,0,5,10,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step286412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286413⟩, True.intro⟩, True.intro⟩, step286414⟩, True.intro⟩, True.intro⟩, step286415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123400 : Forces 13 101 11 [1,3,0,5,10,0,8,6,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step197011
  decide +kernel

theorem step123401 : Forces 13 101 11 [1,3,0,5,0,10,8,6,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step123402 : Forces 13 101 11 [1,3,0,5,0,0,8,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step67477 : Forces 13 101 10 [1,3,0,5,0,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step123398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123399⟩, True.intro⟩, step123400⟩, step123401⟩, True.intro⟩, True.intro⟩, step123402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31811 : Forces 13 101 9 [1,3,0,5,0,0,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step67472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67473⟩, True.intro⟩, step67474⟩, step67475⟩, True.intro⟩, True.intro⟩, step67476⟩, True.intro⟩, step67477⟩, True.intro⟩
  decide +kernel

theorem step31812 : Forces 13 101 9 [1,3,0,5,0,0,0,6,8,7,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step67478 : Forces 13 101 10 [1,3,0,5,0,0,0,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step67479 : Forces 13 101 10 [1,3,9,5,0,0,0,6,0,7,8,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step197012 : Forces 13 101 12 [1,3,0,5,9,0,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step197013 : Forces 13 101 12 [1,3,11,5,9,0,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step286416 : Forces 13 101 13 [1,3,0,5,9,11,0,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step286417 : Forces 13 101 13 [1,3,12,5,9,11,0,6,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step366976 : Forces 13 101 14 [1,3,0,5,9,11,12,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step366977 : Forces 13 101 14 [1,3,13,5,9,11,12,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step366978 : Forces 13 101 14 [1,3,0,5,9,11,12,6,13,7,8,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step286418 : Forces 13 101 13 [1,3,0,5,9,11,12,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step366976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286419 : Forces 13 101 13 [1,3,0,5,9,11,0,6,12,7,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step197014 : Forces 13 101 12 [1,3,0,5,9,11,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step286416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286418⟩, True.intro⟩, step286419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197015 : Forces 13 101 12 [1,3,0,5,9,0,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step197016 : Forces 13 101 12 [1,3,0,5,9,0,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step123403 : Forces 13 101 11 [1,3,0,5,9,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step197012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197013⟩, True.intro⟩, True.intro⟩, step197014⟩, step197015⟩, True.intro⟩, step197016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67480 : Forces 13 101 10 [1,3,0,5,9,0,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step123403
  decide +kernel

theorem step197017 : Forces 13 101 12 [1,3,0,5,0,9,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197018 : Forces 13 101 12 [1,3,11,5,0,9,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step286420 : Forces 13 101 13 [1,3,0,5,11,9,0,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step286421 : Forces 13 101 13 [1,3,12,5,11,9,0,6,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step366979 : Forces 13 101 14 [1,3,0,5,11,9,12,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step366980 : Forces 13 101 14 [1,3,13,5,11,9,12,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step366981 : Forces 13 101 14 [1,3,0,5,11,9,12,6,13,7,8,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step286422 : Forces 13 101 13 [1,3,0,5,11,9,12,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step366979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286423 : Forces 13 101 13 [1,3,0,5,11,9,0,6,12,7,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step197019 : Forces 13 101 12 [1,3,0,5,11,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step286420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286422⟩, True.intro⟩, step286423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197020 : Forces 13 101 12 [1,3,0,5,0,9,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step197021 : Forces 13 101 12 [1,3,0,5,0,9,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step123404 : Forces 13 101 11 [1,3,0,5,0,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step197017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197018⟩, True.intro⟩, step197019⟩, True.intro⟩, step197020⟩, True.intro⟩, step197021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67481 : Forces 13 101 10 [1,3,0,5,0,9,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step123404
  decide +kernel

theorem step67482 : Forces 13 101 10 [1,3,0,5,0,0,9,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step67483 : Forces 13 101 10 [1,3,0,5,0,0,0,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step31813 : Forces 13 101 9 [1,3,0,5,0,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step67478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67479⟩, True.intro⟩, step67480⟩, step67481⟩, step67482⟩, True.intro⟩, step67483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14361 : Forces 13 101 8 [1,3,0,5,0,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step31807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31808⟩, True.intro⟩, step31809⟩, step31810⟩, step31811⟩, True.intro⟩, step31812⟩, True.intro⟩, step31813⟩, True.intro⟩
  decide +kernel

end Pure13L101
