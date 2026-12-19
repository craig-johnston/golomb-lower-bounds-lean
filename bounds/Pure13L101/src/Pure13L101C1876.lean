import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93963 : Forces 13 101 10 [3,1,0,8,0,0,0,6,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step93964 : Forces 13 101 10 [3,1,9,8,0,0,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step157977 : Forces 13 101 11 [3,1,0,8,9,0,0,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step157978 : Forces 13 101 11 [3,1,10,8,9,0,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step241191 : Forces 13 101 12 [3,1,0,8,9,10,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step241192 : Forces 13 101 12 [3,1,11,8,9,10,0,6,0,0,2,5] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step241193 : Forces 13 101 12 [3,1,0,8,9,10,11,6,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step241194 : Forces 13 101 12 [3,1,0,8,9,10,0,6,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step241195 : Forces 13 101 12 [3,1,0,8,9,10,0,6,0,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step157979 : Forces 13 101 11 [3,1,0,8,9,10,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241193⟩, True.intro⟩, step241194⟩, step241195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241196 : Forces 13 101 12 [3,1,0,8,9,0,10,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step241197 : Forces 13 101 12 [3,1,11,8,9,0,10,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step336738 : Forces 13 101 13 [3,1,0,8,9,11,10,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336739 : Forces 13 101 13 [3,1,12,8,9,11,10,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step336740 : Forces 13 101 13 [3,1,0,8,9,11,10,6,12,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step397475 : Forces 13 101 14 [3,1,0,8,9,11,10,6,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397476 : Forces 13 101 14 [3,1,13,8,9,11,10,6,0,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397477 : Forces 13 101 14 [3,1,0,8,9,11,10,6,13,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step336741 : Forces 13 101 13 [3,1,0,8,9,11,10,6,0,12,2,5] [] Required := by
  refine splitGap ?_ step397475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241198 : Forces 13 101 12 [3,1,0,8,9,11,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step336738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336740⟩, step336741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241199 : Forces 13 101 12 [3,1,0,8,9,0,10,6,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step241200 : Forces 13 101 12 [3,1,0,8,9,0,10,6,0,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step157980 : Forces 13 101 11 [3,1,0,8,9,0,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241197⟩, True.intro⟩, True.intro⟩, step241198⟩, True.intro⟩, True.intro⟩, step241199⟩, step241200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157981 : Forces 13 101 11 [3,1,0,8,9,0,0,6,10,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step157982 : Forces 13 101 11 [3,1,0,8,9,0,0,6,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step93965 : Forces 13 101 10 [3,1,0,8,9,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step157977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157978⟩, True.intro⟩, True.intro⟩, step157979⟩, step157980⟩, True.intro⟩, step157981⟩, step157982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157983 : Forces 13 101 11 [3,1,0,8,0,9,0,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157984 : Forces 13 101 11 [3,1,10,8,0,9,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step241201 : Forces 13 101 12 [3,1,0,8,10,9,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step241202 : Forces 13 101 12 [3,1,11,8,10,9,0,6,0,0,2,5] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step336742 : Forces 13 101 13 [3,1,0,8,10,9,11,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336743 : Forces 13 101 13 [3,1,12,8,10,9,11,6,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step336744 : Forces 13 101 13 [3,1,0,8,10,9,11,6,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step336745 : Forces 13 101 13 [3,1,0,8,10,9,11,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241203 : Forces 13 101 12 [3,1,0,8,10,9,11,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step336742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336744⟩, step336745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241204 : Forces 13 101 12 [3,1,0,8,10,9,0,6,11,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step241205 : Forces 13 101 12 [3,1,0,8,10,9,0,6,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step157985 : Forces 13 101 11 [3,1,0,8,10,9,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241203⟩, True.intro⟩, step241204⟩, step241205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241206 : Forces 13 101 12 [3,1,0,8,0,9,10,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241207 : Forces 13 101 12 [3,1,11,8,0,9,10,6,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step241208 : Forces 13 101 12 [3,1,0,8,11,9,10,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step336746 : Forces 13 101 13 [3,1,0,8,0,9,10,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336747 : Forces 13 101 13 [3,1,12,8,0,9,10,6,11,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step336748 : Forces 13 101 13 [3,1,0,8,12,9,10,6,11,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step336749 : Forces 13 101 13 [3,1,0,8,0,9,10,6,11,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step241209 : Forces 13 101 12 [3,1,0,8,0,9,10,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step336746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336747⟩, True.intro⟩, step336748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336750 : Forces 13 101 13 [3,1,0,8,0,9,10,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step336751 : Forces 13 101 13 [3,1,12,8,0,9,10,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429656 : Forces 13 101 15 [3,1,0,8,12,9,10,6,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429657 : Forces 13 101 15 [3,1,14,8,12,9,10,6,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step429658 : Forces 13 101 15 [3,1,0,8,12,9,10,6,14,11,2,5] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step397478 : Forces 13 101 14 [3,1,0,8,12,9,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step429656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336752 : Forces 13 101 13 [3,1,0,8,12,9,10,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step397478
  decide +kernel

theorem step336753 : Forces 13 101 13 [3,1,0,8,0,9,10,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step241210 : Forces 13 101 12 [3,1,0,8,0,9,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step336750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336751⟩, True.intro⟩, step336752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157986 : Forces 13 101 11 [3,1,0,8,0,9,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241207⟩, True.intro⟩, step241208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241209⟩, step241210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241211 : Forces 13 101 12 [3,1,0,8,0,9,0,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241212 : Forces 13 101 12 [3,1,11,8,0,9,0,6,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step241213 : Forces 13 101 12 [3,1,0,8,11,9,0,6,10,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step336754 : Forces 13 101 13 [3,1,0,8,0,9,11,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336755 : Forces 13 101 13 [3,1,12,8,0,9,11,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step336756 : Forces 13 101 13 [3,1,0,8,12,9,11,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step336757 : Forces 13 101 13 [3,1,0,8,0,9,11,6,10,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step241214 : Forces 13 101 12 [3,1,0,8,0,9,11,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step336754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336755⟩, True.intro⟩, step336756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241215 : Forces 13 101 12 [3,1,0,8,0,9,0,6,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157987 : Forces 13 101 11 [3,1,0,8,0,9,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step241211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241212⟩, True.intro⟩, step241213⟩, True.intro⟩, step241214⟩, True.intro⟩, True.intro⟩, step241215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241216 : Forces 13 101 12 [3,1,0,8,0,9,0,6,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241217 : Forces 13 101 12 [3,1,11,8,0,9,0,6,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step397479 : Forces 13 101 14 [3,1,0,8,11,9,0,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step397480 : Forces 13 101 14 [3,1,13,8,11,9,0,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397481 : Forces 13 101 14 [3,1,0,8,11,9,13,6,0,10,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step397482 : Forces 13 101 14 [3,1,0,8,11,9,0,6,13,10,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step336758 : Forces 13 101 13 [3,1,0,8,11,9,0,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step397479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397481⟩, True.intro⟩, step397482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241218 : Forces 13 101 12 [3,1,0,8,11,9,0,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step336758
  decide +kernel

theorem step241219 : Forces 13 101 12 [3,1,0,8,0,9,11,6,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step241220 : Forces 13 101 12 [3,1,0,8,0,9,0,6,11,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step157988 : Forces 13 101 11 [3,1,0,8,0,9,0,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step241216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241217⟩, True.intro⟩, step241218⟩, True.intro⟩, step241219⟩, True.intro⟩, step241220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93966 : Forces 13 101 10 [3,1,0,8,0,9,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step157983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157984⟩, True.intro⟩, step157985⟩, True.intro⟩, step157986⟩, True.intro⟩, step157987⟩, step157988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157989 : Forces 13 101 11 [3,1,0,8,0,0,9,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step157990 : Forces 13 101 11 [3,1,10,8,0,0,9,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step241221 : Forces 13 101 12 [3,1,0,8,10,0,9,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step241222 : Forces 13 101 12 [3,1,11,8,10,0,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step336759 : Forces 13 101 13 [3,1,0,8,10,11,9,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336760 : Forces 13 101 13 [3,1,12,8,10,11,9,6,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step336761 : Forces 13 101 13 [3,1,0,8,10,11,9,6,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step397483 : Forces 13 101 14 [3,1,0,8,10,11,9,6,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397484 : Forces 13 101 14 [3,1,13,8,10,11,9,6,0,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397485 : Forces 13 101 14 [3,1,0,8,10,11,9,6,13,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step336762 : Forces 13 101 13 [3,1,0,8,10,11,9,6,0,12,2,5] [] Required := by
  refine splitGap ?_ step397483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241223 : Forces 13 101 12 [3,1,0,8,10,11,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step336759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336761⟩, step336762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241224 : Forces 13 101 12 [3,1,0,8,10,0,9,6,11,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step241225 : Forces 13 101 12 [3,1,0,8,10,0,9,6,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step157991 : Forces 13 101 11 [3,1,0,8,10,0,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241222⟩, True.intro⟩, True.intro⟩, step241223⟩, True.intro⟩, True.intro⟩, step241224⟩, step241225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241226 : Forces 13 101 12 [3,1,0,8,0,10,9,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241227 : Forces 13 101 12 [3,1,11,8,0,10,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step241228 : Forces 13 101 12 [3,1,0,8,11,10,9,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step336763 : Forces 13 101 13 [3,1,0,8,0,10,9,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336764 : Forces 13 101 13 [3,1,12,8,0,10,9,6,11,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step336765 : Forces 13 101 13 [3,1,0,8,12,10,9,6,11,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step336766 : Forces 13 101 13 [3,1,0,8,0,10,9,6,11,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step241229 : Forces 13 101 12 [3,1,0,8,0,10,9,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step336763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336764⟩, True.intro⟩, step336765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336767 : Forces 13 101 13 [3,1,0,8,0,10,9,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step336768 : Forces 13 101 13 [3,1,12,8,0,10,9,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429659 : Forces 13 101 15 [3,1,0,8,12,10,9,6,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429660 : Forces 13 101 15 [3,1,14,8,12,10,9,6,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step429661 : Forces 13 101 15 [3,1,0,8,12,10,9,6,14,11,2,5] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step397486 : Forces 13 101 14 [3,1,0,8,12,10,9,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step429659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336769 : Forces 13 101 13 [3,1,0,8,12,10,9,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step397486
  decide +kernel

theorem step336770 : Forces 13 101 13 [3,1,0,8,0,10,9,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step241230 : Forces 13 101 12 [3,1,0,8,0,10,9,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step336767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336768⟩, True.intro⟩, step336769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157992 : Forces 13 101 11 [3,1,0,8,0,10,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241227⟩, True.intro⟩, step241228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241229⟩, step241230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157993 : Forces 13 101 11 [3,1,0,8,0,0,9,6,10,0,2,5] [] Required := by
  refine priced 33 [(1,p 0x19314918a40a51c9a239482c518828c2),(2,p 0xc98a48c5209a239482c518828c2),(1,p 0x64b52489a294824418820c2)] ?_
  decide +kernel

theorem step241231 : Forces 13 101 12 [3,1,0,8,0,0,9,6,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step241232 : Forces 13 101 12 [3,1,11,8,0,0,9,6,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step397487 : Forces 13 101 14 [3,1,0,8,11,0,9,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397488 : Forces 13 101 14 [3,1,13,8,11,0,9,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429662 : Forces 13 101 15 [3,1,0,8,11,13,9,6,0,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429663 : Forces 13 101 15 [3,1,14,8,11,13,9,6,0,10,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step429664 : Forces 13 101 15 [3,1,0,8,11,13,9,6,14,10,2,5] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step397489 : Forces 13 101 14 [3,1,0,8,11,13,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step429662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397490 : Forces 13 101 14 [3,1,0,8,11,0,9,6,13,10,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step336771 : Forces 13 101 13 [3,1,0,8,11,0,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step397487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397488⟩, True.intro⟩, True.intro⟩, step397489⟩, True.intro⟩, True.intro⟩, step397490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241233 : Forces 13 101 12 [3,1,0,8,11,0,9,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step336771
  decide +kernel

theorem step397491 : Forces 13 101 14 [3,1,0,8,0,11,9,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step397492 : Forces 13 101 14 [3,1,13,8,0,11,9,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429665 : Forces 13 101 15 [3,1,0,8,13,11,9,6,0,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429666 : Forces 13 101 15 [3,1,14,8,13,11,9,6,0,10,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step429667 : Forces 13 101 15 [3,1,0,8,13,11,9,6,14,10,2,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step397493 : Forces 13 101 14 [3,1,0,8,13,11,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step429665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397494 : Forces 13 101 14 [3,1,0,8,0,11,9,6,13,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step336772 : Forces 13 101 13 [3,1,0,8,0,11,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step397491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397492⟩, True.intro⟩, step397493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241234 : Forces 13 101 12 [3,1,0,8,0,11,9,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step336772
  decide +kernel

theorem step241235 : Forces 13 101 12 [3,1,0,8,0,0,9,6,11,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step157994 : Forces 13 101 11 [3,1,0,8,0,0,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step241231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241232⟩, True.intro⟩, step241233⟩, step241234⟩, True.intro⟩, True.intro⟩, step241235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93967 : Forces 13 101 10 [3,1,0,8,0,0,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step157989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157990⟩, True.intro⟩, step157991⟩, step157992⟩, True.intro⟩, True.intro⟩, step157993⟩, step157994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93968 : Forces 13 101 10 [3,1,0,8,0,0,0,6,9,0,2,5] [] Required := by
  refine priced 10001 [(571,p 0x3262923148269a239482c518828c2),(286,p 0x32629231482699e31482c518828c2),(286,p 0x3262922d482699e31482c518820c2),(857,p 0x1e318c)] ?_
  decide +kernel

theorem step93969 : Forces 13 101 10 [3,1,0,8,0,0,0,6,0,9,2,5] [] Required := by
  refine priced 10003 [(435,p 0x1931282689e31482c518820c2),(435,p 0x192d282689e314824418820c2),(652,p 0x1725282279a294824418820c2),(2826,p 0x79a294a)] ?_
  decide +kernel

theorem step45799 : Forces 13 101 9 [3,1,0,8,0,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step93963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93964⟩, True.intro⟩, step93965⟩, step93966⟩, step93967⟩, True.intro⟩, step93968⟩, step93969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93970 : Forces 13 101 10 [3,1,0,0,8,0,0,6,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step93971 : Forces 13 101 10 [3,1,9,0,8,0,0,6,0,0,2,5] [] Required := by
  refine priced 10001 [(278,p 0x32c98941344731468a41852082902),(833,p 0x3299294113c631458841842082102),(2500,p 0x2e99294113463142108),(833,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step157995 : Forces 13 101 11 [3,1,0,9,8,0,0,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step157996 : Forces 13 101 11 [3,1,10,9,8,0,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step241236 : Forces 13 101 12 [3,1,0,9,8,10,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step241237 : Forces 13 101 12 [3,1,11,9,8,10,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step241238 : Forces 13 101 12 [3,1,0,9,8,10,11,6,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step241239 : Forces 13 101 12 [3,1,0,9,8,10,0,6,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step241240 : Forces 13 101 12 [3,1,0,9,8,10,0,6,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step157997 : Forces 13 101 11 [3,1,0,9,8,10,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241238⟩, True.intro⟩, step241239⟩, step241240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241241 : Forces 13 101 12 [3,1,0,9,8,0,10,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step241242 : Forces 13 101 12 [3,1,11,9,8,0,10,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step336773 : Forces 13 101 13 [3,1,0,9,8,11,10,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336774 : Forces 13 101 13 [3,1,12,9,8,11,10,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step336775 : Forces 13 101 13 [3,1,0,9,8,11,10,6,12,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336776 : Forces 13 101 13 [3,1,0,9,8,11,10,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241243 : Forces 13 101 12 [3,1,0,9,8,11,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step336773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336775⟩, step336776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241244 : Forces 13 101 12 [3,1,0,9,8,0,10,6,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step241245 : Forces 13 101 12 [3,1,0,9,8,0,10,6,0,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step157998 : Forces 13 101 11 [3,1,0,9,8,0,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241242⟩, True.intro⟩, True.intro⟩, step241243⟩, True.intro⟩, True.intro⟩, step241244⟩, step241245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157999 : Forces 13 101 11 [3,1,0,9,8,0,0,6,10,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step158000 : Forces 13 101 11 [3,1,0,9,8,0,0,6,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step93972 : Forces 13 101 10 [3,1,0,9,8,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step157995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157996⟩, True.intro⟩, True.intro⟩, step157997⟩, step157998⟩, True.intro⟩, step157999⟩, step158000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158001 : Forces 13 101 11 [3,1,0,0,8,9,0,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step158002 : Forces 13 101 11 [3,1,10,0,8,9,0,6,0,0,2,5] [] Required := by
  refine priced 10004 [(455,p 0x1964c4a0992730839478c41862083102),(454,p 0x65325282239cc2c420c2104),(2273,p 0x2e992940839c2108)] ?_
  decide +kernel

theorem step241246 : Forces 13 101 12 [3,1,0,10,8,9,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step241247 : Forces 13 101 12 [3,1,11,10,8,9,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step241248 : Forces 13 101 12 [3,1,0,10,8,9,11,6,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step241249 : Forces 13 101 12 [3,1,0,10,8,9,0,6,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step241250 : Forces 13 101 12 [3,1,0,10,8,9,0,6,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step158003 : Forces 13 101 11 [3,1,0,10,8,9,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241248⟩, True.intro⟩, step241249⟩, step241250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241251 : Forces 13 101 12 [3,1,0,0,8,9,10,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step241252 : Forces 13 101 12 [3,1,11,0,8,9,10,6,0,0,2,5] [] Required := by
  refine priced 10002 [(1429,p 0x32992940949c58841842082102),(2857,p 0x174c94a02108)] ?_
  decide +kernel

theorem step241253 : Forces 13 101 12 [3,1,0,11,8,9,10,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step241254 : Forces 13 101 12 [3,1,0,0,8,9,10,6,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step336777 : Forces 13 101 13 [3,1,0,0,8,9,10,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step336778 : Forces 13 101 13 [3,1,12,0,8,9,10,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429668 : Forces 13 101 15 [3,1,0,12,8,9,10,6,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429669 : Forces 13 101 15 [3,1,14,12,8,9,10,6,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step429670 : Forces 13 101 15 [3,1,0,12,8,9,10,6,14,11,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step397495 : Forces 13 101 14 [3,1,0,12,8,9,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step429668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336779 : Forces 13 101 13 [3,1,0,12,8,9,10,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step397495
  decide +kernel

theorem step336780 : Forces 13 101 13 [3,1,0,0,8,9,10,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step241255 : Forces 13 101 12 [3,1,0,0,8,9,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step336777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336778⟩, step336779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158004 : Forces 13 101 11 [3,1,0,0,8,9,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241252⟩, step241253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241254⟩, step241255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241256 : Forces 13 101 12 [3,1,0,0,8,9,0,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step241257 : Forces 13 101 12 [3,1,11,0,8,9,0,6,10,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839468a41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step241258 : Forces 13 101 12 [3,1,0,11,8,9,0,6,10,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step241259 : Forces 13 101 12 [3,1,0,0,8,9,11,6,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step241260 : Forces 13 101 12 [3,1,0,0,8,9,0,6,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step158005 : Forces 13 101 11 [3,1,0,0,8,9,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step241256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241257⟩, step241258⟩, True.intro⟩, True.intro⟩, step241259⟩, True.intro⟩, True.intro⟩, step241260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158006 : Forces 13 101 11 [3,1,0,0,8,9,0,6,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step93973 : Forces 13 101 10 [3,1,0,0,8,9,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step158001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158002⟩, step158003⟩, True.intro⟩, True.intro⟩, step158004⟩, True.intro⟩, step158005⟩, step158006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158007 : Forces 13 101 11 [3,1,0,0,8,0,9,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step158008 : Forces 13 101 11 [3,1,10,0,8,0,9,6,0,0,2,5] [] Required := by
  refine priced 10001 [(1429,p 0x653252822318a2c420c2104),(2857,p 0x2e99294063182108),(1428,p 0x1294863182108)] ?_
  decide +kernel

theorem step241261 : Forces 13 101 12 [3,1,0,10,8,0,9,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step241262 : Forces 13 101 12 [3,1,11,10,8,0,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step336781 : Forces 13 101 13 [3,1,0,10,8,11,9,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336782 : Forces 13 101 13 [3,1,12,10,8,11,9,6,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step336783 : Forces 13 101 13 [3,1,0,10,8,11,9,6,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step336784 : Forces 13 101 13 [3,1,0,10,8,11,9,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241263 : Forces 13 101 12 [3,1,0,10,8,11,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step336781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336783⟩, step336784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241264 : Forces 13 101 12 [3,1,0,10,8,0,9,6,11,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step241265 : Forces 13 101 12 [3,1,0,10,8,0,9,6,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step158009 : Forces 13 101 11 [3,1,0,10,8,0,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241262⟩, True.intro⟩, True.intro⟩, step241263⟩, True.intro⟩, True.intro⟩, step241264⟩, step241265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241266 : Forces 13 101 12 [3,1,0,0,8,10,9,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step241267 : Forces 13 101 12 [3,1,11,0,8,10,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step241268 : Forces 13 101 12 [3,1,0,11,8,10,9,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step336785 : Forces 13 101 13 [3,1,0,0,8,10,9,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336786 : Forces 13 101 13 [3,1,12,0,8,10,9,6,11,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0xb5282108)] ?_
  decide +kernel

theorem step336787 : Forces 13 101 13 [3,1,0,12,8,10,9,6,11,0,2,5] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0x64c52462902c518820c2)] ?_
  decide +kernel

theorem step336788 : Forces 13 101 13 [3,1,0,0,8,10,9,6,11,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step241269 : Forces 13 101 12 [3,1,0,0,8,10,9,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step336785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336786⟩, step336787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241270 : Forces 13 101 12 [3,1,0,0,8,10,9,6,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step158010 : Forces 13 101 11 [3,1,0,0,8,10,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241267⟩, step241268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241269⟩, step241270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241271 : Forces 13 101 12 [3,1,0,0,8,0,9,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step241272 : Forces 13 101 12 [3,1,11,0,8,0,9,6,10,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step241273 : Forces 13 101 12 [3,1,0,11,8,0,9,6,10,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step336789 : Forces 13 101 13 [3,1,0,0,8,11,9,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336790 : Forces 13 101 13 [3,1,12,0,8,11,9,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step336791 : Forces 13 101 13 [3,1,0,12,8,11,9,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step336792 : Forces 13 101 13 [3,1,0,0,8,11,9,6,10,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241274 : Forces 13 101 12 [3,1,0,0,8,11,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step336789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336790⟩, step336791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241275 : Forces 13 101 12 [3,1,0,0,8,0,9,6,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step158011 : Forces 13 101 11 [3,1,0,0,8,0,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step241271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241272⟩, step241273⟩, True.intro⟩, step241274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241276 : Forces 13 101 12 [3,1,0,0,8,0,9,6,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step241277 : Forces 13 101 12 [3,1,11,0,8,0,9,6,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step397496 : Forces 13 101 14 [3,1,0,11,8,0,9,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397497 : Forces 13 101 14 [3,1,13,11,8,0,9,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429671 : Forces 13 101 15 [3,1,0,11,8,13,9,6,0,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429672 : Forces 13 101 15 [3,1,14,11,8,13,9,6,0,10,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step429673 : Forces 13 101 15 [3,1,0,11,8,13,9,6,14,10,2,5] [] Required := by
  refine collision 3 6 7 11 32 ?_
  decide +kernel

theorem step397498 : Forces 13 101 14 [3,1,0,11,8,13,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step429671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397499 : Forces 13 101 14 [3,1,0,11,8,0,9,6,13,10,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step336793 : Forces 13 101 13 [3,1,0,11,8,0,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step397496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397497⟩, True.intro⟩, True.intro⟩, step397498⟩, True.intro⟩, True.intro⟩, step397499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241278 : Forces 13 101 12 [3,1,0,11,8,0,9,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step336793
  decide +kernel

theorem step241279 : Forces 13 101 12 [3,1,0,0,8,11,9,6,0,10,2,5] [] Required := by
  refine priced 10004 [(556,p 0x3262502d2712930f2c518828c2),(1666,p 0x992940b1c318818c2),(1111,p 0x2108)] ?_
  decide +kernel

theorem step241280 : Forces 13 101 12 [3,1,0,0,8,0,9,6,11,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step158012 : Forces 13 101 11 [3,1,0,0,8,0,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step241276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241277⟩, step241278⟩, True.intro⟩, step241279⟩, True.intro⟩, True.intro⟩, step241280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93974 : Forces 13 101 10 [3,1,0,0,8,0,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step158007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158008⟩, step158009⟩, True.intro⟩, step158010⟩, True.intro⟩, True.intro⟩, step158011⟩, step158012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93975 : Forces 13 101 10 [3,1,0,0,8,0,0,6,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x326292314826990628d2c518828c2)] ?_
  decide +kernel

theorem step93976 : Forces 13 101 10 [3,1,0,0,8,0,0,6,0,9,2,5] [] Required := by
  refine priced 11 [(1,p 0x19312826890628d2c518820c2),(1,p 0x1325282278c628b1c318818c2),(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step45800 : Forces 13 101 9 [3,1,0,0,8,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step93970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93971⟩, step93972⟩, True.intro⟩, step93973⟩, step93974⟩, True.intro⟩, step93975⟩, step93976⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
