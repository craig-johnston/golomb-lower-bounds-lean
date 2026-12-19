import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43420 : Forces 13 101 9 [1,0,0,7,0,6,0,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step153523 : Forces 13 101 11 [1,8,0,7,0,6,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step234957 : Forces 13 101 12 [1,8,10,7,0,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step234958 : Forces 13 101 12 [1,8,10,7,11,6,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step234959 : Forces 13 101 12 [1,8,10,7,0,6,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step330502 : Forces 13 101 13 [1,8,10,7,0,6,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step330503 : Forces 13 101 13 [1,8,10,7,12,6,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step330504 : Forces 13 101 13 [1,8,10,7,0,6,12,11,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step330505 : Forces 13 101 13 [1,8,10,7,0,6,0,11,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234960 : Forces 13 101 12 [1,8,10,7,0,6,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330503⟩, True.intro⟩, step330504⟩, True.intro⟩, True.intro⟩, step330505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234961 : Forces 13 101 12 [1,8,10,7,0,6,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step153524 : Forces 13 101 11 [1,8,10,7,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234958⟩, True.intro⟩, step234959⟩, step234960⟩, True.intro⟩, step234961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234962 : Forces 13 101 12 [1,8,0,7,10,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234963 : Forces 13 101 12 [1,8,11,7,10,6,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step234964 : Forces 13 101 12 [1,8,0,7,10,6,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step330506 : Forces 13 101 13 [1,8,0,7,10,6,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step330507 : Forces 13 101 13 [1,8,12,7,10,6,0,11,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step330508 : Forces 13 101 13 [1,8,0,7,10,6,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step330509 : Forces 13 101 13 [1,8,0,7,10,6,0,11,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234965 : Forces 13 101 12 [1,8,0,7,10,6,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330508⟩, True.intro⟩, True.intro⟩, step330509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234966 : Forces 13 101 12 [1,8,0,7,10,6,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step153525 : Forces 13 101 11 [1,8,0,7,10,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234964⟩, step234965⟩, True.intro⟩, step234966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234967 : Forces 13 101 12 [1,8,0,7,0,6,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step330510 : Forces 13 101 13 [1,8,11,7,0,6,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330511 : Forces 13 101 13 [1,8,11,7,12,6,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step330512 : Forces 13 101 13 [1,8,11,7,0,6,10,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330513 : Forces 13 101 13 [1,8,11,7,0,6,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 8 11 19 ?_
  decide +kernel

theorem step234968 : Forces 13 101 12 [1,8,11,7,0,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330511⟩, True.intro⟩, True.intro⟩, step330512⟩, True.intro⟩, step330513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330514 : Forces 13 101 13 [1,8,0,7,11,6,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330515 : Forces 13 101 13 [1,8,12,7,11,6,10,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step330516 : Forces 13 101 13 [1,8,0,7,11,6,10,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330517 : Forces 13 101 13 [1,8,0,7,11,6,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234969 : Forces 13 101 12 [1,8,0,7,11,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330516⟩, True.intro⟩, step330517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330518 : Forces 13 101 13 [1,8,0,7,0,6,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330519 : Forces 13 101 13 [1,8,12,7,0,6,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step330520 : Forces 13 101 13 [1,8,0,7,12,6,10,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step330521 : Forces 13 101 13 [1,8,0,7,0,6,10,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234970 : Forces 13 101 12 [1,8,0,7,0,6,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330519⟩, True.intro⟩, step330520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234971 : Forces 13 101 12 [1,8,0,7,0,6,10,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step153526 : Forces 13 101 11 [1,8,0,7,0,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234968⟩, True.intro⟩, step234969⟩, True.intro⟩, True.intro⟩, step234970⟩, True.intro⟩, step234971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234972 : Forces 13 101 12 [1,8,0,7,0,6,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step330522 : Forces 13 101 13 [1,8,11,7,0,6,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step330523 : Forces 13 101 13 [1,8,11,7,12,6,0,10,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step330524 : Forces 13 101 13 [1,8,11,7,0,6,12,10,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step330525 : Forces 13 101 13 [1,8,11,7,0,6,0,10,4,12,3,2] [] Required := by
  refine collision 1 3 8 11 19 ?_
  decide +kernel

theorem step234973 : Forces 13 101 12 [1,8,11,7,0,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330523⟩, True.intro⟩, step330524⟩, True.intro⟩, True.intro⟩, step330525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330526 : Forces 13 101 13 [1,8,0,7,11,6,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step330527 : Forces 13 101 13 [1,8,12,7,11,6,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step330528 : Forces 13 101 13 [1,8,0,7,11,6,12,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step330529 : Forces 13 101 13 [1,8,0,7,11,6,0,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234974 : Forces 13 101 12 [1,8,0,7,11,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330528⟩, True.intro⟩, True.intro⟩, step330529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330530 : Forces 13 101 13 [1,8,0,7,0,6,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330531 : Forces 13 101 13 [1,8,12,7,0,6,11,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step330532 : Forces 13 101 13 [1,8,0,7,12,6,11,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step330533 : Forces 13 101 13 [1,8,0,7,0,6,11,10,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234975 : Forces 13 101 12 [1,8,0,7,0,6,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330531⟩, True.intro⟩, step330532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234976 : Forces 13 101 12 [1,8,0,7,0,6,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153527 : Forces 13 101 11 [1,8,0,7,0,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234973⟩, True.intro⟩, step234974⟩, True.intro⟩, step234975⟩, True.intro⟩, True.intro⟩, step234976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153528 : Forces 13 101 11 [1,8,0,7,0,6,0,0,4,10,3,2] [] Required := by
  refine priced 33 [(2,p 0x65320e61e314824418820c2),(5,p 0x4d11ce61a314824318818c2),(1,p 0x99e39cc34529018c6)] ?_
  decide +kernel

theorem step90325 : Forces 13 101 10 [1,8,0,7,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153524⟩, True.intro⟩, step153525⟩, True.intro⟩, step153526⟩, step153527⟩, True.intro⟩, step153528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43421 : Forces 13 101 9 [1,8,0,7,0,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90325
  decide +kernel

theorem step90326 : Forces 13 101 10 [1,0,8,7,0,6,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e622394814a3162882),(1,p 0x19314926990730f18a4122082),(1,p 0x314a2688e730d14a40e1882)] ?_
  decide +kernel

theorem step234977 : Forces 13 101 12 [1,9,8,7,0,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step234978 : Forces 13 101 12 [1,9,8,7,11,6,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step234979 : Forces 13 101 12 [1,9,8,7,0,6,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step234980 : Forces 13 101 12 [1,9,8,7,0,6,0,11,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step234981 : Forces 13 101 12 [1,9,8,7,0,6,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153529 : Forces 13 101 11 [1,9,8,7,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234978⟩, True.intro⟩, step234979⟩, step234980⟩, True.intro⟩, step234981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90327 : Forces 13 101 10 [1,9,8,7,0,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153529
  decide +kernel

theorem step90328 : Forces 13 101 10 [1,0,8,7,9,6,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step90329 : Forces 13 101 10 [1,0,8,7,0,6,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step153530 : Forces 13 101 11 [1,0,8,7,0,6,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step330534 : Forces 13 101 13 [1,10,8,7,0,6,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step330535 : Forces 13 101 13 [1,10,8,7,12,6,0,9,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step330536 : Forces 13 101 13 [1,10,8,7,0,6,12,9,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step330537 : Forces 13 101 13 [1,10,8,7,0,6,0,9,4,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step234982 : Forces 13 101 12 [1,10,8,7,0,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330535⟩, True.intro⟩, step330536⟩, True.intro⟩, True.intro⟩, step330537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153531 : Forces 13 101 11 [1,10,8,7,0,6,0,9,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234982
  decide +kernel

theorem step153532 : Forces 13 101 11 [1,0,8,7,10,6,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step153533 : Forces 13 101 11 [1,0,8,7,0,6,10,9,4,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x326292314822394818a3162882),(869,p 0x32629229481e314814a3122082),(653,p 0xa1082)] ?_
  decide +kernel

theorem step153534 : Forces 13 101 11 [1,0,8,7,0,6,0,9,4,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step90330 : Forces 13 101 10 [1,0,8,7,0,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153531⟩, True.intro⟩, True.intro⟩, step153532⟩, True.intro⟩, step153533⟩, True.intro⟩, True.intro⟩, step153534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90331 : Forces 13 101 10 [1,0,8,7,0,6,0,0,4,9,3,2] [] Required := by
  refine priced 10000 [(417,p 0x65524e61e394818a3122082),(416,p 0x55120e61e314818a3122082),(1250,p 0x2688e730d14a40e1882)] ?_
  decide +kernel

theorem step43422 : Forces 13 101 9 [1,0,8,7,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90327⟩, True.intro⟩, True.intro⟩, step90328⟩, True.intro⟩, step90329⟩, step90330⟩, True.intro⟩, step90331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90332 : Forces 13 101 10 [1,0,0,7,8,6,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step234983 : Forces 13 101 12 [1,9,0,7,8,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234984 : Forces 13 101 12 [1,9,11,7,8,6,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step330538 : Forces 13 101 13 [1,9,0,7,8,6,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330539 : Forces 13 101 13 [1,9,12,7,8,6,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step330540 : Forces 13 101 13 [1,9,0,7,8,6,11,12,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step330541 : Forces 13 101 13 [1,9,0,7,8,6,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234985 : Forces 13 101 12 [1,9,0,7,8,6,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330540⟩, True.intro⟩, step330541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234986 : Forces 13 101 12 [1,9,0,7,8,6,0,11,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step234987 : Forces 13 101 12 [1,9,0,7,8,6,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step153535 : Forces 13 101 11 [1,9,0,7,8,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234985⟩, step234986⟩, True.intro⟩, step234987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90333 : Forces 13 101 10 [1,9,0,7,8,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153535
  decide +kernel

theorem step90334 : Forces 13 101 10 [1,0,9,7,8,6,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xc98a4994c939841ca1ce4162882),(666,p 0x64c5249a641cc1ce5122082)] ?_
  decide +kernel

theorem step90335 : Forces 13 101 10 [1,0,0,7,8,6,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step90336 : Forces 13 101 10 [1,0,0,7,8,6,0,9,4,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step90337 : Forces 13 101 10 [1,0,0,7,8,6,0,0,4,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step43423 : Forces 13 101 9 [1,0,0,7,8,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90333⟩, step90334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90335⟩, step90336⟩, True.intro⟩, step90337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90338 : Forces 13 101 10 [1,0,0,7,0,6,8,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step234988 : Forces 13 101 12 [1,9,0,7,0,6,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step330542 : Forces 13 101 13 [1,9,11,7,0,6,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330543 : Forces 13 101 13 [1,9,11,7,12,6,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step330544 : Forces 13 101 13 [1,9,11,7,0,6,8,12,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step330545 : Forces 13 101 13 [1,9,11,7,0,6,8,0,4,12,3,2] [] Required := by
  refine collision 0 3 8 12 21 ?_
  decide +kernel

theorem step234989 : Forces 13 101 12 [1,9,11,7,0,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330543⟩, True.intro⟩, True.intro⟩, step330544⟩, True.intro⟩, step330545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330546 : Forces 13 101 13 [1,9,0,7,11,6,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330547 : Forces 13 101 13 [1,9,12,7,11,6,8,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step330548 : Forces 13 101 13 [1,9,0,7,11,6,8,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step330549 : Forces 13 101 13 [1,9,0,7,11,6,8,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234990 : Forces 13 101 12 [1,9,0,7,11,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330548⟩, True.intro⟩, step330549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330550 : Forces 13 101 13 [1,9,0,7,0,6,8,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330551 : Forces 13 101 13 [1,9,12,7,0,6,8,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step330552 : Forces 13 101 13 [1,9,0,7,12,6,8,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step330553 : Forces 13 101 13 [1,9,0,7,0,6,8,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234991 : Forces 13 101 12 [1,9,0,7,0,6,8,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330551⟩, True.intro⟩, step330552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234992 : Forces 13 101 12 [1,9,0,7,0,6,8,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step153536 : Forces 13 101 11 [1,9,0,7,0,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234989⟩, True.intro⟩, step234990⟩, True.intro⟩, True.intro⟩, step234991⟩, True.intro⟩, step234992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90339 : Forces 13 101 10 [1,9,0,7,0,6,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153536
  decide +kernel

theorem step90340 : Forces 13 101 10 [1,0,9,7,0,6,8,0,4,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step153537 : Forces 13 101 11 [1,0,0,7,9,6,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a49925071283084145962882),(1,p 0x64c52499283884184922082),(1,p 0x62944c841c38e1882)] ?_
  decide +kernel

theorem step330554 : Forces 13 101 13 [1,10,0,7,9,6,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330555 : Forces 13 101 13 [1,10,12,7,9,6,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step330556 : Forces 13 101 13 [1,10,0,7,9,6,8,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step330557 : Forces 13 101 13 [1,10,0,7,9,6,8,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step234993 : Forces 13 101 12 [1,10,0,7,9,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330556⟩, True.intro⟩, step330557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153538 : Forces 13 101 11 [1,10,0,7,9,6,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234993
  decide +kernel

theorem step153539 : Forces 13 101 11 [1,0,10,7,9,6,8,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step153540 : Forces 13 101 11 [1,0,0,7,9,6,8,10,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step153541 : Forces 13 101 11 [1,0,0,7,9,6,8,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90341 : Forces 13 101 10 [1,0,0,7,9,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153538⟩, step153539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153540⟩, True.intro⟩, step153541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90342 : Forces 13 101 10 [1,0,0,7,0,6,8,9,4,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x19314918a40c51c628c4c929079a3082),(435,p 0x64c5245a903c62905922082),(1304,p 0x38a1082)] ?_
  decide +kernel

theorem step90343 : Forces 13 101 10 [1,0,0,7,0,6,8,0,4,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step43424 : Forces 13 101 9 [1,0,0,7,0,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90339⟩, step90340⟩, True.intro⟩, step90341⟩, True.intro⟩, True.intro⟩, step90342⟩, True.intro⟩, step90343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90344 : Forces 13 101 10 [1,0,0,7,0,6,0,8,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step234994 : Forces 13 101 12 [1,9,0,7,0,6,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step395208 : Forces 13 101 14 [1,9,11,7,0,6,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step395209 : Forces 13 101 14 [1,9,11,7,13,6,0,8,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step395210 : Forces 13 101 14 [1,9,11,7,0,6,13,8,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step395211 : Forces 13 101 14 [1,9,11,7,0,6,0,8,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step330558 : Forces 13 101 13 [1,9,11,7,0,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step395208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395209⟩, True.intro⟩, step395210⟩, True.intro⟩, True.intro⟩, step395211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234995 : Forces 13 101 12 [1,9,11,7,0,6,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step330558
  decide +kernel

theorem step234996 : Forces 13 101 12 [1,9,0,7,11,6,0,8,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step395212 : Forces 13 101 14 [1,9,0,7,0,6,11,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step395213 : Forces 13 101 14 [1,9,13,7,0,6,11,8,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step395214 : Forces 13 101 14 [1,9,0,7,13,6,11,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step395215 : Forces 13 101 14 [1,9,0,7,0,6,11,8,4,13,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step330559 : Forces 13 101 13 [1,9,0,7,0,6,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step395212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395213⟩, True.intro⟩, step395214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234997 : Forces 13 101 12 [1,9,0,7,0,6,11,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step330559
  decide +kernel

theorem step234998 : Forces 13 101 12 [1,9,0,7,0,6,0,8,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step153542 : Forces 13 101 11 [1,9,0,7,0,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234995⟩, True.intro⟩, step234996⟩, True.intro⟩, step234997⟩, True.intro⟩, True.intro⟩, step234998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90345 : Forces 13 101 10 [1,9,0,7,0,6,0,8,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153542
  decide +kernel

theorem step153543 : Forces 13 101 11 [1,0,9,7,0,6,0,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step395216 : Forces 13 101 14 [1,10,9,7,0,6,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step395217 : Forces 13 101 14 [1,10,9,7,13,6,0,8,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step395218 : Forces 13 101 14 [1,10,9,7,0,6,13,8,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step395219 : Forces 13 101 14 [1,10,9,7,0,6,0,8,4,13,3,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step330560 : Forces 13 101 13 [1,10,9,7,0,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step395216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395217⟩, True.intro⟩, step395218⟩, True.intro⟩, True.intro⟩, step395219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234999 : Forces 13 101 12 [1,10,9,7,0,6,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step330560
  decide +kernel

theorem step153544 : Forces 13 101 11 [1,10,9,7,0,6,0,8,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234999
  decide +kernel

theorem step153545 : Forces 13 101 11 [1,0,9,7,10,6,0,8,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step153546 : Forces 13 101 11 [1,0,9,7,0,6,10,8,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step153547 : Forces 13 101 11 [1,0,9,7,0,6,0,8,4,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step90346 : Forces 13 101 10 [1,0,9,7,0,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153544⟩, True.intro⟩, True.intro⟩, step153545⟩, True.intro⟩, step153546⟩, True.intro⟩, True.intro⟩, step153547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90347 : Forces 13 101 10 [1,0,0,7,9,6,0,8,4,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step90348 : Forces 13 101 10 [1,0,0,7,0,6,9,8,4,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x19314918a40c51c628c4c929079a3082),(435,p 0x64c5245a903c62905922082),(1304,p 0x38a1082)] ?_
  decide +kernel

theorem step90349 : Forces 13 101 10 [1,0,0,7,0,6,0,8,4,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43425 : Forces 13 101 9 [1,0,0,7,0,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step90344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90345⟩, step90346⟩, True.intro⟩, step90347⟩, True.intro⟩, step90348⟩, True.intro⟩, True.intro⟩, step90349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43426 : Forces 13 101 9 [1,0,0,7,0,6,0,0,4,8,3,2] [] Required := by
  refine priced 9998 [(833,p 0xca649cc3c72904922082),(1250,p 0x99e39cc34629048e1882)] ?_
  decide +kernel

theorem step19386 : Forces 13 101 8 [1,0,0,7,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43421⟩, step43422⟩, True.intro⟩, step43423⟩, True.intro⟩, step43424⟩, step43425⟩, True.intro⟩, step43426⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
