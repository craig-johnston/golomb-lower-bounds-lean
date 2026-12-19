import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39152 : Forces 13 101 9 [1,5,0,4,0,0,0,3,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step39153 : Forces 13 101 9 [1,5,8,4,0,0,0,3,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step39154 : Forces 13 101 9 [1,5,0,4,8,0,0,3,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x32c989415448314418834518828c2)] ?_
  decide +kernel

theorem step142620 : Forces 13 101 11 [1,5,0,4,0,8,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142621 : Forces 13 101 11 [1,5,10,4,0,8,0,3,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step142622 : Forces 13 101 11 [1,5,0,4,10,8,0,3,0,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0a92730839441c834618830c2),(454,p 0x1964c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step220697 : Forces 13 101 12 [1,5,0,4,0,8,10,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step220698 : Forces 13 101 12 [1,5,11,4,0,8,10,3,0,0,7,2] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step220699 : Forces 13 101 12 [1,5,0,4,11,8,10,3,0,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0x32c98940a49c4a4c34618830c2),(454,p 0x32c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step313977 : Forces 13 101 13 [1,5,0,4,0,8,10,3,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step313978 : Forces 13 101 13 [1,5,12,4,0,8,10,3,11,0,7,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step313979 : Forces 13 101 13 [1,5,0,4,12,8,10,3,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step313980 : Forces 13 101 13 [1,5,0,4,0,8,10,3,11,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step220700 : Forces 13 101 12 [1,5,0,4,0,8,10,3,11,0,7,2] [] Required := by
  refine splitGap ?_ step313977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313978⟩, True.intro⟩, step313979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220701 : Forces 13 101 12 [1,5,0,4,0,8,10,3,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step142623 : Forces 13 101 11 [1,5,0,4,0,8,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step220697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220698⟩, True.intro⟩, step220699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220700⟩, step220701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220702 : Forces 13 101 12 [1,5,0,4,0,8,0,3,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220703 : Forces 13 101 12 [1,5,11,4,0,8,0,3,10,0,7,2] [] Required := by
  refine priced 25 [(1,p 0xc98a48c520a9273111ca40c51862883142),(3,p 0x19294914a41320e61a3148)] ?_
  decide +kernel

theorem step220704 : Forces 13 101 12 [1,5,0,4,11,8,0,3,10,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839441c834518828c2),(1,p 0xc98a48c520992730839439c834518828c2)] ?_
  decide +kernel

theorem step313981 : Forces 13 101 13 [1,5,0,4,0,8,11,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step313982 : Forces 13 101 13 [1,5,12,4,0,8,11,3,10,0,7,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step313983 : Forces 13 101 13 [1,5,0,4,12,8,11,3,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step313984 : Forces 13 101 13 [1,5,0,4,0,8,11,3,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step220705 : Forces 13 101 12 [1,5,0,4,0,8,11,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step313981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313982⟩, True.intro⟩, step313983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220706 : Forces 13 101 12 [1,5,0,4,0,8,0,3,10,11,7,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step142624 : Forces 13 101 11 [1,5,0,4,0,8,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step220702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220703⟩, True.intro⟩, step220704⟩, True.intro⟩, step220705⟩, True.intro⟩, True.intro⟩, step220706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220707 : Forces 13 101 12 [1,5,0,4,0,8,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220708 : Forces 13 101 12 [1,5,11,4,0,8,0,3,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step220709 : Forces 13 101 12 [1,5,0,4,11,8,0,3,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step220710 : Forces 13 101 12 [1,5,0,4,0,8,11,3,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step313985 : Forces 13 101 13 [1,5,0,4,0,8,0,3,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step313986 : Forces 13 101 13 [1,5,12,4,0,8,0,3,11,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step313987 : Forces 13 101 13 [1,5,0,4,12,8,0,3,11,10,7,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step313988 : Forces 13 101 13 [1,5,0,4,0,8,12,3,11,10,7,2] [] Required := by
  refine priced 9999 [(451,p 0x26414834618830c2),(75,p 0x2231482c418820c2),(677,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step220711 : Forces 13 101 12 [1,5,0,4,0,8,0,3,11,10,7,2] [] Required := by
  refine splitGap ?_ step313985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313986⟩, True.intro⟩, step313987⟩, True.intro⟩, step313988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142625 : Forces 13 101 11 [1,5,0,4,0,8,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step220707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220708⟩, True.intro⟩, step220709⟩, True.intro⟩, step220710⟩, True.intro⟩, step220711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81825 : Forces 13 101 10 [1,5,0,4,0,8,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step142620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142621⟩, True.intro⟩, step142622⟩, True.intro⟩, step142623⟩, True.intro⟩, step142624⟩, step142625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39155 : Forces 13 101 9 [1,5,0,4,0,8,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81825
  decide +kernel

theorem step142626 : Forces 13 101 11 [1,5,0,4,0,0,8,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step142627 : Forces 13 101 11 [1,5,10,4,0,0,8,3,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x65525281293913452902946)] ?_
  decide +kernel

theorem step313989 : Forces 13 101 13 [1,5,0,4,10,0,8,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313990 : Forces 13 101 13 [1,5,12,4,10,0,8,3,0,0,7,2] [] Required := by
  refine priced 5 [(1,p 0x1954a4a04a4e4463143188)] ?_
  decide +kernel

theorem step313991 : Forces 13 101 13 [1,5,0,4,10,12,8,3,0,0,7,2] [] Required := by
  refine priced 49 [(4,p 0x32c98940a49c4a4c34518828c2),(1,p 0x1954a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step313992 : Forces 13 101 13 [1,5,0,4,10,0,8,3,12,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step384556 : Forces 13 101 14 [1,5,0,4,10,0,8,3,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384557 : Forces 13 101 14 [1,5,13,4,10,0,8,3,0,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step384558 : Forces 13 101 14 [1,5,0,4,10,13,8,3,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step384559 : Forces 13 101 14 [1,5,0,4,10,0,8,3,13,12,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step313993 : Forces 13 101 13 [1,5,0,4,10,0,8,3,0,12,7,2] [] Required := by
  refine splitGap ?_ step384556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384557⟩, True.intro⟩, True.intro⟩, step384558⟩, True.intro⟩, True.intro⟩, step384559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220712 : Forces 13 101 12 [1,5,0,4,10,0,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step313989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313990⟩, True.intro⟩, True.intro⟩, step313991⟩, True.intro⟩, True.intro⟩, step313992⟩, step313993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142628 : Forces 13 101 11 [1,5,0,4,10,0,8,3,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step220712
  decide +kernel

theorem step313994 : Forces 13 101 13 [1,5,0,4,0,10,8,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step313995 : Forces 13 101 13 [1,5,12,4,0,10,8,3,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step384560 : Forces 13 101 14 [1,5,0,4,12,10,8,3,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step384561 : Forces 13 101 14 [1,5,13,4,12,10,8,3,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step384562 : Forces 13 101 14 [1,5,0,4,12,10,8,3,13,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step384563 : Forces 13 101 14 [1,5,0,4,12,10,8,3,0,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step313996 : Forces 13 101 13 [1,5,0,4,12,10,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step384560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384562⟩, step384563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384564 : Forces 13 101 14 [1,5,0,4,0,10,8,3,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step384565 : Forces 13 101 14 [1,5,13,4,0,10,8,3,12,0,7,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step384566 : Forces 13 101 14 [1,5,0,4,13,10,8,3,12,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step384567 : Forces 13 101 14 [1,5,0,4,0,10,8,3,12,13,7,2] [] Required := by
  refine priced 9999 [(769,p 0x2241482c518828c2),(513,p 0x1a294824418820c2)] ?_
  decide +kernel

theorem step313997 : Forces 13 101 13 [1,5,0,4,0,10,8,3,12,0,7,2] [] Required := by
  refine splitGap ?_ step384564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384565⟩, True.intro⟩, step384566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313998 : Forces 13 101 13 [1,5,0,4,0,10,8,3,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step220713 : Forces 13 101 12 [1,5,0,4,0,10,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step313994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313995⟩, True.intro⟩, step313996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313997⟩, step313998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142629 : Forces 13 101 11 [1,5,0,4,0,10,8,3,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step220713
  decide +kernel

theorem step313999 : Forces 13 101 13 [1,5,0,4,0,0,8,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step314000 : Forces 13 101 13 [1,5,12,4,0,0,8,3,10,0,7,2] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step314001 : Forces 13 101 13 [1,5,0,4,12,0,8,3,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step422324 : Forces 13 101 15 [1,5,0,4,0,12,8,3,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step422325 : Forces 13 101 15 [1,5,14,4,0,12,8,3,10,0,7,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step422326 : Forces 13 101 15 [1,5,0,4,14,12,8,3,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step422327 : Forces 13 101 15 [1,5,0,4,0,12,8,3,10,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step384568 : Forces 13 101 14 [1,5,0,4,0,12,8,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step422324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422325⟩, True.intro⟩, step422326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314002 : Forces 13 101 13 [1,5,0,4,0,12,8,3,10,0,7,2] [] Required := by
  refine advance 7 9 ?_ step384568
  decide +kernel

theorem step314003 : Forces 13 101 13 [1,5,0,4,0,0,8,3,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step220714 : Forces 13 101 12 [1,5,0,4,0,0,8,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step313999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314000⟩, True.intro⟩, step314001⟩, step314002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142630 : Forces 13 101 11 [1,5,0,4,0,0,8,3,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step220714
  decide +kernel

theorem step314004 : Forces 13 101 13 [1,5,0,4,0,0,8,3,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step314005 : Forces 13 101 13 [1,5,12,4,0,0,8,3,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step384569 : Forces 13 101 14 [1,5,0,4,12,0,8,3,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384570 : Forces 13 101 14 [1,5,13,4,12,0,8,3,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step422328 : Forces 13 101 15 [1,5,0,4,12,13,8,3,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422329 : Forces 13 101 15 [1,5,14,4,12,13,8,3,0,10,7,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step422330 : Forces 13 101 15 [1,5,0,4,12,13,8,3,14,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step384571 : Forces 13 101 14 [1,5,0,4,12,13,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step422328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384572 : Forces 13 101 14 [1,5,0,4,12,0,8,3,13,10,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step314006 : Forces 13 101 13 [1,5,0,4,12,0,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step384569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384570⟩, True.intro⟩, True.intro⟩, step384571⟩, True.intro⟩, True.intro⟩, step384572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384573 : Forces 13 101 14 [1,5,0,4,0,12,8,3,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384574 : Forces 13 101 14 [1,5,13,4,0,12,8,3,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step384575 : Forces 13 101 14 [1,5,0,4,13,12,8,3,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step384576 : Forces 13 101 14 [1,5,0,4,0,12,8,3,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step314007 : Forces 13 101 13 [1,5,0,4,0,12,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step384573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384574⟩, True.intro⟩, step384575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314008 : Forces 13 101 13 [1,5,0,4,0,0,8,3,12,10,7,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step220715 : Forces 13 101 12 [1,5,0,4,0,0,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step314004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314005⟩, True.intro⟩, step314006⟩, step314007⟩, True.intro⟩, True.intro⟩, step314008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142631 : Forces 13 101 11 [1,5,0,4,0,0,8,3,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step220715
  decide +kernel

theorem step81826 : Forces 13 101 10 [1,5,0,4,0,0,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step142626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142627⟩, True.intro⟩, step142628⟩, step142629⟩, True.intro⟩, True.intro⟩, step142630⟩, step142631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39156 : Forces 13 101 9 [1,5,0,4,0,0,8,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81826
  decide +kernel

theorem step142632 : Forces 13 101 11 [1,5,0,4,0,0,0,3,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step142633 : Forces 13 101 11 [1,5,10,4,0,0,0,3,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134cf18a40a51852882942),(1,p 0x89a294a)] ?_
  decide +kernel

theorem step142634 : Forces 13 101 11 [1,5,0,4,10,0,0,3,8,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c9314398834518828c2),(527,p 0x19314918a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step314009 : Forces 13 101 13 [1,5,0,4,0,10,0,3,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step384577 : Forces 13 101 14 [1,5,12,4,0,10,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step384578 : Forces 13 101 14 [1,5,12,4,13,10,0,3,8,0,7,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step384579 : Forces 13 101 14 [1,5,12,4,0,10,13,3,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step384580 : Forces 13 101 14 [1,5,12,4,0,10,0,3,8,13,7,2] [] Required := by
  refine collision 0 4 9 12 22 ?_
  decide +kernel

theorem step314010 : Forces 13 101 13 [1,5,12,4,0,10,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step384577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384578⟩, True.intro⟩, step384579⟩, True.intro⟩, True.intro⟩, step384580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314011 : Forces 13 101 13 [1,5,0,4,12,10,0,3,8,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520a92730939441c834618830c2),(2,p 0xc98a48c520a92730839439c834518828c2),(2,p 0x64c524629054939841ca2c518828c2)] ?_
  decide +kernel

theorem step384581 : Forces 13 101 14 [1,5,0,4,0,10,12,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step384582 : Forces 13 101 14 [1,5,13,4,0,10,12,3,8,0,7,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step384583 : Forces 13 101 14 [1,5,0,4,13,10,12,3,8,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step384584 : Forces 13 101 14 [1,5,0,4,0,10,12,3,8,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step314012 : Forces 13 101 13 [1,5,0,4,0,10,12,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step384581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384582⟩, True.intro⟩, step384583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314013 : Forces 13 101 13 [1,5,0,4,0,10,0,3,8,12,7,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step220716 : Forces 13 101 12 [1,5,0,4,0,10,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step314009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314010⟩, True.intro⟩, step314011⟩, True.intro⟩, step314012⟩, True.intro⟩, True.intro⟩, step314013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142635 : Forces 13 101 11 [1,5,0,4,0,10,0,3,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step220716
  decide +kernel

theorem step314014 : Forces 13 101 13 [1,5,0,4,0,0,10,3,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step314015 : Forces 13 101 13 [1,5,12,4,0,0,10,3,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step314016 : Forces 13 101 13 [1,5,0,4,12,0,10,3,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step422331 : Forces 13 101 15 [1,5,0,4,0,12,10,3,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step440266 : Forces 13 101 16 [1,5,14,4,0,12,10,3,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step440267 : Forces 13 101 16 [1,5,14,4,15,12,10,3,8,0,7,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step440268 : Forces 13 101 16 [1,5,14,4,0,12,10,3,8,15,7,2] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step422332 : Forces 13 101 15 [1,5,14,4,0,12,10,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step440266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422333 : Forces 13 101 15 [1,5,0,4,14,12,10,3,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step422334 : Forces 13 101 15 [1,5,0,4,0,12,10,3,8,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step384585 : Forces 13 101 14 [1,5,0,4,0,12,10,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step422331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422332⟩, True.intro⟩, step422333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314017 : Forces 13 101 13 [1,5,0,4,0,12,10,3,8,0,7,2] [] Required := by
  refine advance 6 8 ?_ step384585
  decide +kernel

theorem step314018 : Forces 13 101 13 [1,5,0,4,0,0,10,3,8,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step220717 : Forces 13 101 12 [1,5,0,4,0,0,10,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step314014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314015⟩, True.intro⟩, step314016⟩, step314017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142636 : Forces 13 101 11 [1,5,0,4,0,0,10,3,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step220717
  decide +kernel

theorem step142637 : Forces 13 101 11 [1,5,0,4,0,0,0,3,8,10,7,2] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step81827 : Forces 13 101 10 [1,5,0,4,0,0,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step142632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142633⟩, True.intro⟩, step142634⟩, step142635⟩, step142636⟩, True.intro⟩, True.intro⟩, step142637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39157 : Forces 13 101 9 [1,5,0,4,0,0,0,3,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81827
  decide +kernel

theorem step142638 : Forces 13 101 11 [1,5,0,4,0,0,0,3,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step142639 : Forces 13 101 11 [1,5,10,4,0,0,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step220718 : Forces 13 101 12 [1,5,0,4,10,0,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step220719 : Forces 13 101 12 [1,5,11,4,10,0,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step314019 : Forces 13 101 13 [1,5,0,4,10,11,0,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step314020 : Forces 13 101 13 [1,5,12,4,10,11,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step314021 : Forces 13 101 13 [1,5,0,4,10,11,12,3,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step314022 : Forces 13 101 13 [1,5,0,4,10,11,0,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220720 : Forces 13 101 12 [1,5,0,4,10,11,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step314019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314021⟩, True.intro⟩, step314022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220721 : Forces 13 101 12 [1,5,0,4,10,0,11,3,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step220722 : Forces 13 101 12 [1,5,0,4,10,0,0,3,11,8,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step142640 : Forces 13 101 11 [1,5,0,4,10,0,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step220718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220719⟩, True.intro⟩, True.intro⟩, step220720⟩, step220721⟩, True.intro⟩, step220722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220723 : Forces 13 101 12 [1,5,0,4,0,10,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220724 : Forces 13 101 12 [1,5,11,4,0,10,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step220725 : Forces 13 101 12 [1,5,0,4,11,10,0,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step314023 : Forces 13 101 13 [1,5,0,4,0,10,11,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314024 : Forces 13 101 13 [1,5,12,4,0,10,11,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step384586 : Forces 13 101 14 [1,5,0,4,12,10,11,3,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step384587 : Forces 13 101 14 [1,5,13,4,12,10,11,3,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step384588 : Forces 13 101 14 [1,5,0,4,12,10,11,3,13,8,7,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step314025 : Forces 13 101 13 [1,5,0,4,12,10,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step384586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314026 : Forces 13 101 13 [1,5,0,4,0,10,11,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220726 : Forces 13 101 12 [1,5,0,4,0,10,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step314023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314024⟩, True.intro⟩, step314025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220727 : Forces 13 101 12 [1,5,0,4,0,10,0,3,11,8,7,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step142641 : Forces 13 101 11 [1,5,0,4,0,10,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step220723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220724⟩, True.intro⟩, step220725⟩, True.intro⟩, step220726⟩, True.intro⟩, step220727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220728 : Forces 13 101 12 [1,5,0,4,0,0,10,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step220729 : Forces 13 101 12 [1,5,11,4,0,0,10,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step220730 : Forces 13 101 12 [1,5,0,4,11,0,10,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step314027 : Forces 13 101 13 [1,5,0,4,0,11,10,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314028 : Forces 13 101 13 [1,5,12,4,0,11,10,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step422335 : Forces 13 101 15 [1,5,0,4,12,11,10,3,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422336 : Forces 13 101 15 [1,5,14,4,12,11,10,3,0,8,7,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step422337 : Forces 13 101 15 [1,5,0,4,12,11,10,3,14,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step384589 : Forces 13 101 14 [1,5,0,4,12,11,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step422335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314029 : Forces 13 101 13 [1,5,0,4,12,11,10,3,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step384589
  decide +kernel

theorem step314030 : Forces 13 101 13 [1,5,0,4,0,11,10,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220731 : Forces 13 101 12 [1,5,0,4,0,11,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step314027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314028⟩, True.intro⟩, step314029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220732 : Forces 13 101 12 [1,5,0,4,0,0,10,3,11,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step142642 : Forces 13 101 11 [1,5,0,4,0,0,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step220728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220729⟩, True.intro⟩, step220730⟩, step220731⟩, True.intro⟩, True.intro⟩, step220732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142643 : Forces 13 101 11 [1,5,0,4,0,0,0,3,10,8,7,2] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step81828 : Forces 13 101 10 [1,5,0,4,0,0,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step142638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142639⟩, True.intro⟩, step142640⟩, step142641⟩, step142642⟩, True.intro⟩, step142643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39158 : Forces 13 101 9 [1,5,0,4,0,0,0,3,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step81828
  decide +kernel

theorem step17579 : Forces 13 101 8 [1,5,0,4,0,0,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step39152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39153⟩, True.intro⟩, step39154⟩, step39155⟩, step39156⟩, True.intro⟩, step39157⟩, step39158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3137 : Forces 13 101 6 [1,0,5,4,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 10004 [(31,p 0x19659312832ca2414820a3162882),(62,p 0x196593128329a2394818a3162882),(308,p 0x1965931282689e314818a3122082),(772,p 0x1965529282689e314814a3122082),(308,p 0x1965529282689a314814a3122082),(62,p 0x1965525282689a294814a3122082),(31,p 0x1965525282289a294814a3122082),(62,p 0x19655252822896294814a3122082)] ?_
  decide +kernel

theorem step3138 : Forces 13 101 6 [1,0,0,4,5,0,0,3,0,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x1965931282a99062883106962882),(527,p 0x196592d282689062873105962882),(526,p 0x19294a0a1082)] ?_
  decide +kernel

end Pure13L101
