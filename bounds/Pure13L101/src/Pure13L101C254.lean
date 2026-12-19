import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step56367 : Forces 13 101 10 [1,5,0,2,0,0,0,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step56368 : Forces 13 101 10 [1,5,9,2,0,0,0,8,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step108349 : Forces 13 101 11 [1,5,0,2,9,0,0,8,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step108350 : Forces 13 101 11 [1,5,10,2,9,0,0,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step108351 : Forces 13 101 11 [1,5,0,2,9,10,0,8,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0990730839441c834518828c2),(1,p 0x5494a439ce)] ?_
  decide +kernel

theorem step262953 : Forces 13 101 13 [1,5,0,2,9,0,10,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step262954 : Forces 13 101 13 [1,5,12,2,9,0,10,8,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step353371 : Forces 13 101 14 [1,5,0,2,9,12,10,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step353372 : Forces 13 101 14 [1,5,13,2,9,12,10,8,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step353373 : Forces 13 101 14 [1,5,0,2,9,12,10,8,13,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step406041 : Forces 13 101 15 [1,5,0,2,9,12,10,8,0,13,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step406042 : Forces 13 101 15 [1,5,14,2,9,12,10,8,0,13,4,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step406043 : Forces 13 101 15 [1,5,0,2,9,12,10,8,14,13,4,3] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step353374 : Forces 13 101 14 [1,5,0,2,9,12,10,8,0,13,4,3] [] Required := by
  refine splitGap ?_ step406041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262955 : Forces 13 101 13 [1,5,0,2,9,12,10,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step353371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353373⟩, step353374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353375 : Forces 13 101 14 [1,5,0,2,9,0,10,8,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step353376 : Forces 13 101 14 [1,5,13,2,9,0,10,8,12,0,4,3] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step406044 : Forces 13 101 15 [1,5,0,2,9,13,10,8,12,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406045 : Forces 13 101 15 [1,5,14,2,9,13,10,8,12,0,4,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step406046 : Forces 13 101 15 [1,5,0,2,9,13,10,8,12,14,4,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step353377 : Forces 13 101 14 [1,5,0,2,9,13,10,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step406044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353378 : Forces 13 101 14 [1,5,0,2,9,0,10,8,12,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step262956 : Forces 13 101 13 [1,5,0,2,9,0,10,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step353375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353376⟩, True.intro⟩, True.intro⟩, step353377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353379 : Forces 13 101 14 [1,5,0,2,9,0,10,8,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353380 : Forces 13 101 14 [1,5,13,2,9,0,10,8,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step406047 : Forces 13 101 15 [1,5,0,2,9,13,10,8,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step406048 : Forces 13 101 15 [1,5,14,2,9,13,10,8,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step406049 : Forces 13 101 15 [1,5,0,2,9,13,10,8,14,12,4,3] [] Required := by
  refine collision 3 7 7 10 34 ?_
  decide +kernel

theorem step353381 : Forces 13 101 14 [1,5,0,2,9,13,10,8,0,12,4,3] [] Required := by
  refine splitGap ?_ step406047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406050 : Forces 13 101 15 [1,5,0,2,9,0,10,8,13,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step406051 : Forces 13 101 15 [1,5,14,2,9,0,10,8,13,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step406052 : Forces 13 101 15 [1,5,0,2,9,14,10,8,13,12,4,3] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step353382 : Forces 13 101 14 [1,5,0,2,9,0,10,8,13,12,4,3] [] Required := by
  refine splitGap ?_ step406050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406051⟩, True.intro⟩, True.intro⟩, step406052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262957 : Forces 13 101 13 [1,5,0,2,9,0,10,8,0,12,4,3] [] Required := by
  refine splitGap ?_ step353379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353380⟩, True.intro⟩, True.intro⟩, step353381⟩, True.intro⟩, True.intro⟩, step353382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174855 : Forces 13 101 12 [1,5,0,2,9,0,10,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step262953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262954⟩, True.intro⟩, True.intro⟩, step262955⟩, True.intro⟩, True.intro⟩, step262956⟩, step262957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108352 : Forces 13 101 11 [1,5,0,2,9,0,10,8,0,0,4,3] [] Required := by
  refine advance 3 5 ?_ step174855
  decide +kernel

theorem step108353 : Forces 13 101 11 [1,5,0,2,9,0,0,8,10,0,4,3] [] Required := by
  refine priced 4999 [(345,p 0x19314918a4154c8314418834518828c2),(172,p 0x19314918a41344731439882c518828c2)] ?_
  decide +kernel

theorem step108354 : Forces 13 101 11 [1,5,0,2,9,0,0,8,0,10,4,3] [] Required := by
  refine priced 9 [(1,p 0xc98941344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step56369 : Forces 13 101 10 [1,5,0,2,9,0,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step108349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108350⟩, True.intro⟩, True.intro⟩, step108351⟩, step108352⟩, True.intro⟩, step108353⟩, step108354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108355 : Forces 13 101 11 [1,5,0,2,0,9,0,8,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108356 : Forces 13 101 11 [1,5,10,2,0,9,0,8,0,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x6592d282641cc3462902946),(3,p 0x65525282241cc3462902946)] ?_
  decide +kernel

theorem step174856 : Forces 13 101 12 [1,5,0,2,10,9,0,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step174857 : Forces 13 101 12 [1,5,11,2,10,9,0,8,0,0,4,3] [] Required := by
  refine collision 0 4 4 6 19 ?_
  decide +kernel

theorem step174858 : Forces 13 101 12 [1,5,0,2,10,9,11,8,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step174859 : Forces 13 101 12 [1,5,0,2,10,9,0,8,11,0,4,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step353383 : Forces 13 101 14 [1,5,0,2,10,9,0,8,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step353384 : Forces 13 101 14 [1,5,13,2,10,9,0,8,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353385 : Forces 13 101 14 [1,5,0,2,10,9,13,8,0,11,4,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step353386 : Forces 13 101 14 [1,5,0,2,10,9,0,8,13,11,4,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step262958 : Forces 13 101 13 [1,5,0,2,10,9,0,8,0,11,4,3] [] Required := by
  refine splitGap ?_ step353383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353385⟩, True.intro⟩, step353386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174860 : Forces 13 101 12 [1,5,0,2,10,9,0,8,0,11,4,3] [] Required := by
  refine advance 3 5 ?_ step262958
  decide +kernel

theorem step108357 : Forces 13 101 11 [1,5,0,2,10,9,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step174856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174858⟩, True.intro⟩, step174859⟩, step174860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174861 : Forces 13 101 12 [1,5,0,2,0,9,10,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174862 : Forces 13 101 12 [1,5,11,2,0,9,10,8,0,0,4,3] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step262959 : Forces 13 101 13 [1,5,0,2,11,9,10,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step262960 : Forces 13 101 13 [1,5,12,2,11,9,10,8,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step262961 : Forces 13 101 13 [1,5,0,2,11,9,10,8,12,0,4,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step262962 : Forces 13 101 13 [1,5,0,2,11,9,10,8,0,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step174863 : Forces 13 101 12 [1,5,0,2,11,9,10,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step262959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262961⟩, step262962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174864 : Forces 13 101 12 [1,5,0,2,0,9,10,8,11,0,4,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step174865 : Forces 13 101 12 [1,5,0,2,0,9,10,8,0,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step108358 : Forces 13 101 11 [1,5,0,2,0,9,10,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step174861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174862⟩, True.intro⟩, step174863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174864⟩, step174865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174866 : Forces 13 101 12 [1,5,0,2,0,9,0,8,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174867 : Forces 13 101 12 [1,5,11,2,0,9,0,8,10,0,4,3] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step262963 : Forces 13 101 13 [1,5,0,2,11,9,0,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step262964 : Forces 13 101 13 [1,5,12,2,11,9,0,8,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step262965 : Forces 13 101 13 [1,5,0,2,11,9,12,8,10,0,4,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step262966 : Forces 13 101 13 [1,5,0,2,11,9,0,8,10,12,4,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step174868 : Forces 13 101 12 [1,5,0,2,11,9,0,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step262963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262965⟩, True.intro⟩, True.intro⟩, step262966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262967 : Forces 13 101 13 [1,5,0,2,0,9,11,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262968 : Forces 13 101 13 [1,5,12,2,0,9,11,8,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step353387 : Forces 13 101 14 [1,5,0,2,12,9,11,8,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step353388 : Forces 13 101 14 [1,5,13,2,12,9,11,8,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step353389 : Forces 13 101 14 [1,5,0,2,12,9,11,8,10,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step262969 : Forces 13 101 13 [1,5,0,2,12,9,11,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step353387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262970 : Forces 13 101 13 [1,5,0,2,0,9,11,8,10,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174869 : Forces 13 101 12 [1,5,0,2,0,9,11,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step262967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262968⟩, True.intro⟩, step262969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174870 : Forces 13 101 12 [1,5,0,2,0,9,0,8,10,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step108359 : Forces 13 101 11 [1,5,0,2,0,9,0,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step174866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174867⟩, True.intro⟩, step174868⟩, True.intro⟩, step174869⟩, True.intro⟩, True.intro⟩, step174870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174871 : Forces 13 101 12 [1,5,0,2,0,9,0,8,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174872 : Forces 13 101 12 [1,5,11,2,0,9,0,8,0,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step262971 : Forces 13 101 13 [1,5,0,2,11,9,0,8,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step262972 : Forces 13 101 13 [1,5,12,2,11,9,0,8,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step262973 : Forces 13 101 13 [1,5,0,2,11,9,12,8,0,10,4,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step262974 : Forces 13 101 13 [1,5,0,2,11,9,0,8,12,10,4,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step174873 : Forces 13 101 12 [1,5,0,2,11,9,0,8,0,10,4,3] [] Required := by
  refine splitGap ?_ step262971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262973⟩, True.intro⟩, step262974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262975 : Forces 13 101 13 [1,5,0,2,0,9,11,8,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262976 : Forces 13 101 13 [1,5,12,2,0,9,11,8,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step262977 : Forces 13 101 13 [1,5,0,2,12,9,11,8,0,10,4,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step262978 : Forces 13 101 13 [1,5,0,2,0,9,11,8,12,10,4,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step174874 : Forces 13 101 12 [1,5,0,2,0,9,11,8,0,10,4,3] [] Required := by
  refine splitGap ?_ step262975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262976⟩, True.intro⟩, step262977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262979 : Forces 13 101 13 [1,5,0,2,0,9,0,8,11,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262980 : Forces 13 101 13 [1,5,12,2,0,9,0,8,11,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step262981 : Forces 13 101 13 [1,5,0,2,12,9,0,8,11,10,4,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step262982 : Forces 13 101 13 [1,5,0,2,0,9,12,8,11,10,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step174875 : Forces 13 101 12 [1,5,0,2,0,9,0,8,11,10,4,3] [] Required := by
  refine splitGap ?_ step262979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262980⟩, True.intro⟩, step262981⟩, True.intro⟩, step262982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108360 : Forces 13 101 11 [1,5,0,2,0,9,0,8,0,10,4,3] [] Required := by
  refine splitGap ?_ step174871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174872⟩, True.intro⟩, step174873⟩, True.intro⟩, step174874⟩, True.intro⟩, step174875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56370 : Forces 13 101 10 [1,5,0,2,0,9,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step108355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108356⟩, True.intro⟩, step108357⟩, True.intro⟩, step108358⟩, True.intro⟩, step108359⟩, step108360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108361 : Forces 13 101 11 [1,5,0,2,0,0,9,8,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108362 : Forces 13 101 11 [1,5,10,2,0,0,9,8,0,0,4,3] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step174876 : Forces 13 101 12 [1,5,0,2,10,0,9,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step174877 : Forces 13 101 12 [1,5,11,2,10,0,9,8,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step353390 : Forces 13 101 14 [1,5,0,2,10,11,9,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step353391 : Forces 13 101 14 [1,5,13,2,10,11,9,8,0,0,4,3] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step353392 : Forces 13 101 14 [1,5,0,2,10,11,9,8,13,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step353393 : Forces 13 101 14 [1,5,0,2,10,11,9,8,0,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step262983 : Forces 13 101 13 [1,5,0,2,10,11,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step353390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353392⟩, step353393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174878 : Forces 13 101 12 [1,5,0,2,10,11,9,8,0,0,4,3] [] Required := by
  refine advance 3 5 ?_ step262983
  decide +kernel

theorem step353394 : Forces 13 101 14 [1,5,0,2,10,0,9,8,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step353395 : Forces 13 101 14 [1,5,13,2,10,0,9,8,11,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step406053 : Forces 13 101 15 [1,5,0,2,10,13,9,8,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406054 : Forces 13 101 15 [1,5,14,2,10,13,9,8,11,0,4,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step406055 : Forces 13 101 15 [1,5,0,2,10,13,9,8,11,14,4,3] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step353396 : Forces 13 101 14 [1,5,0,2,10,13,9,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step406053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353397 : Forces 13 101 14 [1,5,0,2,10,0,9,8,11,13,4,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step262984 : Forces 13 101 13 [1,5,0,2,10,0,9,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step353394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353395⟩, True.intro⟩, True.intro⟩, step353396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174879 : Forces 13 101 12 [1,5,0,2,10,0,9,8,11,0,4,3] [] Required := by
  refine advance 3 5 ?_ step262984
  decide +kernel

theorem step353398 : Forces 13 101 14 [1,5,0,2,10,0,9,8,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353399 : Forces 13 101 14 [1,5,13,2,10,0,9,8,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step406056 : Forces 13 101 15 [1,5,0,2,10,13,9,8,0,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step406057 : Forces 13 101 15 [1,5,14,2,10,13,9,8,0,11,4,3] [] Required := by
  refine collision 0 4 5 7 22 ?_
  decide +kernel

theorem step406058 : Forces 13 101 15 [1,5,0,2,10,13,9,8,14,11,4,3] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step353400 : Forces 13 101 14 [1,5,0,2,10,13,9,8,0,11,4,3] [] Required := by
  refine splitGap ?_ step406056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406059 : Forces 13 101 15 [1,5,0,2,10,0,9,8,13,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step406060 : Forces 13 101 15 [1,5,14,2,10,0,9,8,13,11,4,3] [] Required := by
  refine collision 1 5 8 12 31 ?_
  decide +kernel

theorem step406061 : Forces 13 101 15 [1,5,0,2,10,14,9,8,13,11,4,3] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step353401 : Forces 13 101 14 [1,5,0,2,10,0,9,8,13,11,4,3] [] Required := by
  refine splitGap ?_ step406059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406060⟩, True.intro⟩, True.intro⟩, step406061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262985 : Forces 13 101 13 [1,5,0,2,10,0,9,8,0,11,4,3] [] Required := by
  refine splitGap ?_ step353398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353399⟩, True.intro⟩, True.intro⟩, step353400⟩, True.intro⟩, True.intro⟩, step353401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174880 : Forces 13 101 12 [1,5,0,2,10,0,9,8,0,11,4,3] [] Required := by
  refine advance 3 5 ?_ step262985
  decide +kernel

theorem step108363 : Forces 13 101 11 [1,5,0,2,10,0,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step174876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174877⟩, True.intro⟩, True.intro⟩, step174878⟩, True.intro⟩, True.intro⟩, step174879⟩, step174880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174881 : Forces 13 101 12 [1,5,0,2,0,10,9,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174882 : Forces 13 101 12 [1,5,11,2,0,10,9,8,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step262986 : Forces 13 101 13 [1,5,0,2,11,10,9,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step262987 : Forces 13 101 13 [1,5,12,2,11,10,9,8,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step406062 : Forces 13 101 15 [1,5,0,2,11,10,9,8,12,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406063 : Forces 13 101 15 [1,5,14,2,11,10,9,8,12,0,4,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step406064 : Forces 13 101 15 [1,5,0,2,11,10,9,8,12,14,4,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step353402 : Forces 13 101 14 [1,5,0,2,11,10,9,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step406062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262988 : Forces 13 101 13 [1,5,0,2,11,10,9,8,12,0,4,3] [] Required := by
  refine advance 3 5 ?_ step353402
  decide +kernel

theorem step262989 : Forces 13 101 13 [1,5,0,2,11,10,9,8,0,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step174883 : Forces 13 101 12 [1,5,0,2,11,10,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step262986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262988⟩, step262989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174884 : Forces 13 101 12 [1,5,0,2,0,10,9,8,11,0,4,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step262990 : Forces 13 101 13 [1,5,0,2,0,10,9,8,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262991 : Forces 13 101 13 [1,5,12,2,0,10,9,8,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step353403 : Forces 13 101 14 [1,5,0,2,12,10,9,8,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step353404 : Forces 13 101 14 [1,5,13,2,12,10,9,8,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353405 : Forces 13 101 14 [1,5,0,2,12,10,9,8,13,11,4,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step262992 : Forces 13 101 13 [1,5,0,2,12,10,9,8,0,11,4,3] [] Required := by
  refine splitGap ?_ step353403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262993 : Forces 13 101 13 [1,5,0,2,0,10,9,8,12,11,4,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step174885 : Forces 13 101 12 [1,5,0,2,0,10,9,8,0,11,4,3] [] Required := by
  refine splitGap ?_ step262990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262991⟩, True.intro⟩, step262992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108364 : Forces 13 101 11 [1,5,0,2,0,10,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step174881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174882⟩, True.intro⟩, step174883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174884⟩, step174885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174886 : Forces 13 101 12 [1,5,0,2,0,0,9,8,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174887 : Forces 13 101 12 [1,5,11,2,0,0,9,8,10,0,4,3] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step262994 : Forces 13 101 13 [1,5,0,2,11,0,9,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step262995 : Forces 13 101 13 [1,5,12,2,11,0,9,8,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step406065 : Forces 13 101 15 [1,5,0,2,11,12,9,8,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406066 : Forces 13 101 15 [1,5,14,2,11,12,9,8,10,0,4,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step406067 : Forces 13 101 15 [1,5,0,2,11,12,9,8,10,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step353406 : Forces 13 101 14 [1,5,0,2,11,12,9,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step406065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262996 : Forces 13 101 13 [1,5,0,2,11,12,9,8,10,0,4,3] [] Required := by
  refine advance 3 5 ?_ step353406
  decide +kernel

theorem step262997 : Forces 13 101 13 [1,5,0,2,11,0,9,8,10,12,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step174888 : Forces 13 101 12 [1,5,0,2,11,0,9,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step262994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262995⟩, True.intro⟩, True.intro⟩, step262996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262998 : Forces 13 101 13 [1,5,0,2,0,11,9,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262999 : Forces 13 101 13 [1,5,12,2,0,11,9,8,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step353407 : Forces 13 101 14 [1,5,0,2,12,11,9,8,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step353408 : Forces 13 101 14 [1,5,13,2,12,11,9,8,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step353409 : Forces 13 101 14 [1,5,0,2,12,11,9,8,10,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step263000 : Forces 13 101 13 [1,5,0,2,12,11,9,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step353407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353410 : Forces 13 101 14 [1,5,0,2,0,11,9,8,10,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353411 : Forces 13 101 14 [1,5,13,2,0,11,9,8,10,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step353412 : Forces 13 101 14 [1,5,0,2,13,11,9,8,10,12,4,3] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step263001 : Forces 13 101 13 [1,5,0,2,0,11,9,8,10,12,4,3] [] Required := by
  refine splitGap ?_ step353410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353411⟩, True.intro⟩, step353412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174889 : Forces 13 101 12 [1,5,0,2,0,11,9,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step262998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262999⟩, True.intro⟩, step263000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174890 : Forces 13 101 12 [1,5,0,2,0,0,9,8,10,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step108365 : Forces 13 101 11 [1,5,0,2,0,0,9,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step174886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174887⟩, True.intro⟩, step174888⟩, step174889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108366 : Forces 13 101 11 [1,5,0,2,0,0,9,8,0,10,4,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step56371 : Forces 13 101 10 [1,5,0,2,0,0,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step108361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108362⟩, True.intro⟩, step108363⟩, step108364⟩, True.intro⟩, True.intro⟩, step108365⟩, step108366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108367 : Forces 13 101 11 [1,5,0,2,0,0,0,8,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step108368 : Forces 13 101 11 [1,5,10,2,0,0,0,8,9,0,4,3] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step174891 : Forces 13 101 12 [1,5,0,2,10,0,0,8,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step174892 : Forces 13 101 12 [1,5,11,2,10,0,0,8,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step353413 : Forces 13 101 14 [1,5,0,2,10,11,0,8,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step353414 : Forces 13 101 14 [1,5,13,2,10,11,0,8,9,0,4,3] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step353415 : Forces 13 101 14 [1,5,0,2,10,11,13,8,9,0,4,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step353416 : Forces 13 101 14 [1,5,0,2,10,11,0,8,9,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step263002 : Forces 13 101 13 [1,5,0,2,10,11,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step353413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353415⟩, True.intro⟩, True.intro⟩, step353416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174893 : Forces 13 101 12 [1,5,0,2,10,11,0,8,9,0,4,3] [] Required := by
  refine advance 3 5 ?_ step263002
  decide +kernel

theorem step353417 : Forces 13 101 14 [1,5,0,2,10,0,11,8,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step353418 : Forces 13 101 14 [1,5,13,2,10,0,11,8,9,0,4,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step406068 : Forces 13 101 15 [1,5,0,2,10,13,11,8,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406069 : Forces 13 101 15 [1,5,14,2,10,13,11,8,9,0,4,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step406070 : Forces 13 101 15 [1,5,0,2,10,13,11,8,9,14,4,3] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step353419 : Forces 13 101 14 [1,5,0,2,10,13,11,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step406068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353420 : Forces 13 101 14 [1,5,0,2,10,0,11,8,9,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step263003 : Forces 13 101 13 [1,5,0,2,10,0,11,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step353417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353418⟩, True.intro⟩, True.intro⟩, step353419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174894 : Forces 13 101 12 [1,5,0,2,10,0,11,8,9,0,4,3] [] Required := by
  refine advance 3 5 ?_ step263003
  decide +kernel

theorem step174895 : Forces 13 101 12 [1,5,0,2,10,0,0,8,9,11,4,3] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2)] ?_
  decide +kernel

theorem step108369 : Forces 13 101 11 [1,5,0,2,10,0,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step174891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174892⟩, True.intro⟩, True.intro⟩, step174893⟩, step174894⟩, True.intro⟩, True.intro⟩, step174895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174896 : Forces 13 101 12 [1,5,0,2,0,10,0,8,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174897 : Forces 13 101 12 [1,5,11,2,0,10,0,8,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step263004 : Forces 13 101 13 [1,5,0,2,11,10,0,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step263005 : Forces 13 101 13 [1,5,12,2,11,10,0,8,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step406071 : Forces 13 101 15 [1,5,0,2,11,10,12,8,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406072 : Forces 13 101 15 [1,5,14,2,11,10,12,8,9,0,4,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step406073 : Forces 13 101 15 [1,5,0,2,11,10,12,8,9,14,4,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step353421 : Forces 13 101 14 [1,5,0,2,11,10,12,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step406071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263006 : Forces 13 101 13 [1,5,0,2,11,10,12,8,9,0,4,3] [] Required := by
  refine advance 3 5 ?_ step353421
  decide +kernel

theorem step263007 : Forces 13 101 13 [1,5,0,2,11,10,0,8,9,12,4,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step174898 : Forces 13 101 12 [1,5,0,2,11,10,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step263004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263006⟩, True.intro⟩, True.intro⟩, step263007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263008 : Forces 13 101 13 [1,5,0,2,0,10,11,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step263009 : Forces 13 101 13 [1,5,12,2,0,10,11,8,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step353422 : Forces 13 101 14 [1,5,0,2,12,10,11,8,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step353423 : Forces 13 101 14 [1,5,13,2,12,10,11,8,9,0,4,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step353424 : Forces 13 101 14 [1,5,0,2,12,10,11,8,9,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step263010 : Forces 13 101 13 [1,5,0,2,12,10,11,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step353422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263011 : Forces 13 101 13 [1,5,0,2,0,10,11,8,9,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174899 : Forces 13 101 12 [1,5,0,2,0,10,11,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step263008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263009⟩, True.intro⟩, step263010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174900 : Forces 13 101 12 [1,5,0,2,0,10,0,8,9,11,4,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step108370 : Forces 13 101 11 [1,5,0,2,0,10,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step174896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174897⟩, True.intro⟩, step174898⟩, True.intro⟩, step174899⟩, True.intro⟩, True.intro⟩, step174900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174901 : Forces 13 101 12 [1,5,0,2,0,0,10,8,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174902 : Forces 13 101 12 [1,5,11,2,0,0,10,8,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step263012 : Forces 13 101 13 [1,5,0,2,11,0,10,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step263013 : Forces 13 101 13 [1,5,12,2,11,0,10,8,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step406074 : Forces 13 101 15 [1,5,0,2,11,12,10,8,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406075 : Forces 13 101 15 [1,5,14,2,11,12,10,8,9,0,4,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step406076 : Forces 13 101 15 [1,5,0,2,11,12,10,8,9,14,4,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step353425 : Forces 13 101 14 [1,5,0,2,11,12,10,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step406074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263014 : Forces 13 101 13 [1,5,0,2,11,12,10,8,9,0,4,3] [] Required := by
  refine advance 3 5 ?_ step353425
  decide +kernel

theorem step263015 : Forces 13 101 13 [1,5,0,2,11,0,10,8,9,12,4,3] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step174903 : Forces 13 101 12 [1,5,0,2,11,0,10,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step263012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263013⟩, True.intro⟩, True.intro⟩, step263014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263016 : Forces 13 101 13 [1,5,0,2,0,11,10,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step263017 : Forces 13 101 13 [1,5,12,2,0,11,10,8,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step353426 : Forces 13 101 14 [1,5,0,2,12,11,10,8,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step353427 : Forces 13 101 14 [1,5,13,2,12,11,10,8,9,0,4,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step353428 : Forces 13 101 14 [1,5,0,2,12,11,10,8,9,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step263018 : Forces 13 101 13 [1,5,0,2,12,11,10,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step353426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263019 : Forces 13 101 13 [1,5,0,2,0,11,10,8,9,12,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step174904 : Forces 13 101 12 [1,5,0,2,0,11,10,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step263016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263017⟩, True.intro⟩, step263018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174905 : Forces 13 101 12 [1,5,0,2,0,0,10,8,9,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step108371 : Forces 13 101 11 [1,5,0,2,0,0,10,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step174901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174902⟩, True.intro⟩, step174903⟩, step174904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108372 : Forces 13 101 11 [1,5,0,2,0,0,0,8,9,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step56372 : Forces 13 101 10 [1,5,0,2,0,0,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step108367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108368⟩, True.intro⟩, step108369⟩, step108370⟩, step108371⟩, True.intro⟩, True.intro⟩, step108372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108373 : Forces 13 101 11 [1,5,0,2,0,0,0,8,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step108374 : Forces 13 101 11 [1,5,10,2,0,0,0,8,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step108375 : Forces 13 101 11 [1,5,0,2,10,0,0,8,0,9,4,3] [] Required := by
  refine priced 9 [(1,p 0xc98941344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step174906 : Forces 13 101 12 [1,5,0,2,0,10,0,8,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174907 : Forces 13 101 12 [1,5,11,2,0,10,0,8,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174908 : Forces 13 101 12 [1,5,0,2,11,10,0,8,0,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step263020 : Forces 13 101 13 [1,5,0,2,0,10,11,8,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step263021 : Forces 13 101 13 [1,5,12,2,0,10,11,8,0,9,4,3] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step433054 : Forces 13 101 16 [1,5,0,2,12,10,11,8,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433055 : Forces 13 101 16 [1,5,15,2,12,10,11,8,0,9,4,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step433056 : Forces 13 101 16 [1,5,0,2,12,10,11,8,15,9,4,3] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step406077 : Forces 13 101 15 [1,5,0,2,12,10,11,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step433054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353429 : Forces 13 101 14 [1,5,0,2,12,10,11,8,0,9,4,3] [] Required := by
  refine advance 3 5 ?_ step406077
  decide +kernel

theorem step263022 : Forces 13 101 13 [1,5,0,2,12,10,11,8,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step353429
  decide +kernel

theorem step263023 : Forces 13 101 13 [1,5,0,2,0,10,11,8,12,9,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step174909 : Forces 13 101 12 [1,5,0,2,0,10,11,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step263020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263021⟩, True.intro⟩, step263022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174910 : Forces 13 101 12 [1,5,0,2,0,10,0,8,11,9,4,3] [] Required := by
  refine priced 9999 [(769,p 0x1320e61e31482c418820c2),(769,p 0x1320e61e314824418820c2),(770,p 0x1ce7162948)] ?_
  decide +kernel

theorem step108376 : Forces 13 101 11 [1,5,0,2,0,10,0,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step174906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174907⟩, True.intro⟩, step174908⟩, True.intro⟩, step174909⟩, True.intro⟩, step174910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174911 : Forces 13 101 12 [1,5,0,2,0,0,10,8,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174912 : Forces 13 101 12 [1,5,11,2,0,0,10,8,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174913 : Forces 13 101 12 [1,5,0,2,11,0,10,8,0,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step263024 : Forces 13 101 13 [1,5,0,2,0,11,10,8,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step263025 : Forces 13 101 13 [1,5,12,2,0,11,10,8,0,9,4,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step433057 : Forces 13 101 16 [1,5,0,2,12,11,10,8,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433058 : Forces 13 101 16 [1,5,15,2,12,11,10,8,0,9,4,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step433059 : Forces 13 101 16 [1,5,0,2,12,11,10,8,15,9,4,3] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step406078 : Forces 13 101 15 [1,5,0,2,12,11,10,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step433057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353430 : Forces 13 101 14 [1,5,0,2,12,11,10,8,0,9,4,3] [] Required := by
  refine advance 3 5 ?_ step406078
  decide +kernel

theorem step263026 : Forces 13 101 13 [1,5,0,2,12,11,10,8,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step353430
  decide +kernel

theorem step263027 : Forces 13 101 13 [1,5,0,2,0,11,10,8,12,9,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step174914 : Forces 13 101 12 [1,5,0,2,0,11,10,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step263024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263025⟩, True.intro⟩, step263026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174915 : Forces 13 101 12 [1,5,0,2,0,0,10,8,11,9,4,3] [] Required := by
  refine priced 16 [(1,p 0x99e39482c518828c2),(1,p 0x99e39482c418820c2)] ?_
  decide +kernel

theorem step108377 : Forces 13 101 11 [1,5,0,2,0,0,10,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step174911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174912⟩, True.intro⟩, step174913⟩, step174914⟩, True.intro⟩, True.intro⟩, step174915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108378 : Forces 13 101 11 [1,5,0,2,0,0,0,8,10,9,4,3] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step56373 : Forces 13 101 10 [1,5,0,2,0,0,0,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step108373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108374⟩, True.intro⟩, step108375⟩, step108376⟩, step108377⟩, True.intro⟩, step108378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25486 : Forces 13 101 9 [1,5,0,2,0,0,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step56367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56368⟩, True.intro⟩, step56369⟩, step56370⟩, step56371⟩, True.intro⟩, step56372⟩, step56373⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
