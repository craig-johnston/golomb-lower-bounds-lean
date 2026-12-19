import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step55717 : Forces 13 101 10 [1,5,0,2,0,0,0,8,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step55718 : Forces 13 101 10 [1,5,9,2,0,0,0,8,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step55719 : Forces 13 101 10 [1,5,0,2,9,0,0,8,0,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x32c98941344831441882c518828c2)] ?_
  decide +kernel

theorem step107536 : Forces 13 101 11 [1,5,0,2,0,9,0,8,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107537 : Forces 13 101 11 [1,5,10,2,0,9,0,8,0,0,3,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step107538 : Forces 13 101 11 [1,5,0,2,10,9,0,8,0,0,3,4] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step173802 : Forces 13 101 12 [1,5,0,2,0,9,10,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173803 : Forces 13 101 12 [1,5,11,2,0,9,10,8,0,0,3,4] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step262061 : Forces 13 101 13 [1,5,0,2,11,9,10,8,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step262062 : Forces 13 101 13 [1,5,12,2,11,9,10,8,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step262063 : Forces 13 101 13 [1,5,0,2,11,9,10,8,12,0,3,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step262064 : Forces 13 101 13 [1,5,0,2,11,9,10,8,0,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step173804 : Forces 13 101 12 [1,5,0,2,11,9,10,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step262061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262063⟩, step262064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173805 : Forces 13 101 12 [1,5,0,2,0,9,10,8,11,0,3,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step173806 : Forces 13 101 12 [1,5,0,2,0,9,10,8,0,11,3,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step107539 : Forces 13 101 11 [1,5,0,2,0,9,10,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step173802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173803⟩, True.intro⟩, step173804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173805⟩, step173806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173807 : Forces 13 101 12 [1,5,0,2,0,9,0,8,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173808 : Forces 13 101 12 [1,5,11,2,0,9,0,8,10,0,3,4] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step173809 : Forces 13 101 12 [1,5,0,2,11,9,0,8,10,0,3,4] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730839441c834518828c2),(172,p 0xc98a48c520990730739439c82c518828c2)] ?_
  decide +kernel

theorem step262065 : Forces 13 101 13 [1,5,0,2,0,9,11,8,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262066 : Forces 13 101 13 [1,5,12,2,0,9,11,8,10,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step262067 : Forces 13 101 13 [1,5,0,2,12,9,11,8,10,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262068 : Forces 13 101 13 [1,5,0,2,0,9,11,8,10,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step173810 : Forces 13 101 12 [1,5,0,2,0,9,11,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step262065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262066⟩, True.intro⟩, step262067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173811 : Forces 13 101 12 [1,5,0,2,0,9,0,8,10,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step107540 : Forces 13 101 11 [1,5,0,2,0,9,0,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step173807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173808⟩, True.intro⟩, step173809⟩, True.intro⟩, step173810⟩, True.intro⟩, True.intro⟩, step173811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173812 : Forces 13 101 12 [1,5,0,2,0,9,0,8,0,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173813 : Forces 13 101 12 [1,5,11,2,0,9,0,8,0,10,3,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step173814 : Forces 13 101 12 [1,5,0,2,11,9,0,8,0,10,3,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262069 : Forces 13 101 13 [1,5,0,2,0,9,11,8,0,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262070 : Forces 13 101 13 [1,5,12,2,0,9,11,8,0,10,3,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432976 : Forces 13 101 16 [1,5,0,2,12,9,11,8,0,10,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432977 : Forces 13 101 16 [1,5,15,2,12,9,11,8,0,10,3,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step432978 : Forces 13 101 16 [1,5,0,2,12,9,11,8,15,10,3,4] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step405914 : Forces 13 101 15 [1,5,0,2,12,9,11,8,0,10,3,4] [] Required := by
  refine splitGap ?_ step432976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353045 : Forces 13 101 14 [1,5,0,2,12,9,11,8,0,10,3,4] [] Required := by
  refine advance 3 5 ?_ step405914
  decide +kernel

theorem step262071 : Forces 13 101 13 [1,5,0,2,12,9,11,8,0,10,3,4] [] Required := by
  refine advance 9 11 ?_ step353045
  decide +kernel

theorem step262072 : Forces 13 101 13 [1,5,0,2,0,9,11,8,12,10,3,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step173815 : Forces 13 101 12 [1,5,0,2,0,9,11,8,0,10,3,4] [] Required := by
  refine splitGap ?_ step262069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262070⟩, True.intro⟩, step262071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173816 : Forces 13 101 12 [1,5,0,2,0,9,0,8,11,10,3,4] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step107541 : Forces 13 101 11 [1,5,0,2,0,9,0,8,0,10,3,4] [] Required := by
  refine splitGap ?_ step173812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173813⟩, True.intro⟩, step173814⟩, True.intro⟩, step173815⟩, True.intro⟩, step173816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55720 : Forces 13 101 10 [1,5,0,2,0,9,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step107536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107537⟩, True.intro⟩, step107538⟩, True.intro⟩, step107539⟩, True.intro⟩, step107540⟩, step107541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107542 : Forces 13 101 11 [1,5,0,2,0,0,9,8,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107543 : Forces 13 101 11 [1,5,10,2,0,0,9,8,0,0,3,4] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step173817 : Forces 13 101 12 [1,5,0,2,10,0,9,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step173818 : Forces 13 101 12 [1,5,11,2,10,0,9,8,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step173819 : Forces 13 101 12 [1,5,0,2,10,11,9,8,0,0,3,4] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step173820 : Forces 13 101 12 [1,5,0,2,10,0,9,8,11,0,3,4] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step353046 : Forces 13 101 14 [1,5,0,2,10,0,9,8,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353047 : Forces 13 101 14 [1,5,13,2,10,0,9,8,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step432979 : Forces 13 101 16 [1,5,0,2,10,13,9,8,0,11,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432980 : Forces 13 101 16 [1,5,15,2,10,13,9,8,0,11,3,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step432981 : Forces 13 101 16 [1,5,0,2,10,13,9,8,15,11,3,4] [] Required := by
  refine collision 3 7 7 10 34 ?_
  decide +kernel

theorem step405915 : Forces 13 101 15 [1,5,0,2,10,13,9,8,0,11,3,4] [] Required := by
  refine splitGap ?_ step432979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353048 : Forces 13 101 14 [1,5,0,2,10,13,9,8,0,11,3,4] [] Required := by
  refine advance 9 11 ?_ step405915
  decide +kernel

theorem step353049 : Forces 13 101 14 [1,5,0,2,10,0,9,8,13,11,3,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step262073 : Forces 13 101 13 [1,5,0,2,10,0,9,8,0,11,3,4] [] Required := by
  refine splitGap ?_ step353046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353047⟩, True.intro⟩, True.intro⟩, step353048⟩, True.intro⟩, True.intro⟩, step353049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173821 : Forces 13 101 12 [1,5,0,2,10,0,9,8,0,11,3,4] [] Required := by
  refine advance 3 5 ?_ step262073
  decide +kernel

theorem step107544 : Forces 13 101 11 [1,5,0,2,10,0,9,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step173817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173818⟩, True.intro⟩, True.intro⟩, step173819⟩, True.intro⟩, True.intro⟩, step173820⟩, step173821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173822 : Forces 13 101 12 [1,5,0,2,0,10,9,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173823 : Forces 13 101 12 [1,5,11,2,0,10,9,8,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step262074 : Forces 13 101 13 [1,5,0,2,11,10,9,8,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step262075 : Forces 13 101 13 [1,5,12,2,11,10,9,8,0,0,3,4] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step262076 : Forces 13 101 13 [1,5,0,2,11,10,9,8,12,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262077 : Forces 13 101 13 [1,5,0,2,11,10,9,8,0,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step173824 : Forces 13 101 12 [1,5,0,2,11,10,9,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step262074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262076⟩, step262077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173825 : Forces 13 101 12 [1,5,0,2,0,10,9,8,11,0,3,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step262078 : Forces 13 101 13 [1,5,0,2,0,10,9,8,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262079 : Forces 13 101 13 [1,5,12,2,0,10,9,8,0,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step262080 : Forces 13 101 13 [1,5,0,2,12,10,9,8,0,11,3,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step353050 : Forces 13 101 14 [1,5,0,2,0,10,9,8,12,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353051 : Forces 13 101 14 [1,5,13,2,0,10,9,8,12,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353052 : Forces 13 101 14 [1,5,0,2,13,10,9,8,12,11,3,4] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step262081 : Forces 13 101 13 [1,5,0,2,0,10,9,8,12,11,3,4] [] Required := by
  refine splitGap ?_ step353050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353051⟩, True.intro⟩, step353052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173826 : Forces 13 101 12 [1,5,0,2,0,10,9,8,0,11,3,4] [] Required := by
  refine splitGap ?_ step262078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262079⟩, True.intro⟩, step262080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107545 : Forces 13 101 11 [1,5,0,2,0,10,9,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step173822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173823⟩, True.intro⟩, step173824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173825⟩, step173826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173827 : Forces 13 101 12 [1,5,0,2,0,0,9,8,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173828 : Forces 13 101 12 [1,5,11,2,0,0,9,8,10,0,3,4] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step173829 : Forces 13 101 12 [1,5,0,2,11,0,9,8,10,0,3,4] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step262082 : Forces 13 101 13 [1,5,0,2,0,11,9,8,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262083 : Forces 13 101 13 [1,5,12,2,0,11,9,8,10,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step262084 : Forces 13 101 13 [1,5,0,2,12,11,9,8,10,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262085 : Forces 13 101 13 [1,5,0,2,0,11,9,8,10,12,3,4] [] Required := by
  refine priced 10000 [(625,p 0x22414834518828c2),(625,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step173830 : Forces 13 101 12 [1,5,0,2,0,11,9,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step262082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262083⟩, True.intro⟩, step262084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173831 : Forces 13 101 12 [1,5,0,2,0,0,9,8,10,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step107546 : Forces 13 101 11 [1,5,0,2,0,0,9,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step173827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173828⟩, True.intro⟩, step173829⟩, step173830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107547 : Forces 13 101 11 [1,5,0,2,0,0,9,8,0,10,3,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step55721 : Forces 13 101 10 [1,5,0,2,0,0,9,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step107542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107543⟩, True.intro⟩, step107544⟩, step107545⟩, True.intro⟩, True.intro⟩, step107546⟩, step107547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107548 : Forces 13 101 11 [1,5,0,2,0,0,0,8,9,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step107549 : Forces 13 101 11 [1,5,10,2,0,0,0,8,9,0,3,4] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step107550 : Forces 13 101 11 [1,5,0,2,10,0,0,8,9,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step173832 : Forces 13 101 12 [1,5,0,2,0,10,0,8,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173833 : Forces 13 101 12 [1,5,11,2,0,10,0,8,9,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step173834 : Forces 13 101 12 [1,5,0,2,11,10,0,8,9,0,3,4] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730839441c834518828c2),(172,p 0xc98a48c520990730739439c82c518828c2)] ?_
  decide +kernel

theorem step262086 : Forces 13 101 13 [1,5,0,2,0,10,11,8,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262087 : Forces 13 101 13 [1,5,12,2,0,10,11,8,9,0,3,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step262088 : Forces 13 101 13 [1,5,0,2,12,10,11,8,9,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262089 : Forces 13 101 13 [1,5,0,2,0,10,11,8,9,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step173835 : Forces 13 101 12 [1,5,0,2,0,10,11,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step262086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262087⟩, True.intro⟩, step262088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173836 : Forces 13 101 12 [1,5,0,2,0,10,0,8,9,11,3,4] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step107551 : Forces 13 101 11 [1,5,0,2,0,10,0,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step173832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173833⟩, True.intro⟩, step173834⟩, True.intro⟩, step173835⟩, True.intro⟩, True.intro⟩, step173836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173837 : Forces 13 101 12 [1,5,0,2,0,0,10,8,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173838 : Forces 13 101 12 [1,5,11,2,0,0,10,8,9,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step173839 : Forces 13 101 12 [1,5,0,2,11,0,10,8,9,0,3,4] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step262090 : Forces 13 101 13 [1,5,0,2,0,11,10,8,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262091 : Forces 13 101 13 [1,5,12,2,0,11,10,8,9,0,3,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step262092 : Forces 13 101 13 [1,5,0,2,12,11,10,8,9,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262093 : Forces 13 101 13 [1,5,0,2,0,11,10,8,9,12,3,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step173840 : Forces 13 101 12 [1,5,0,2,0,11,10,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step262090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262091⟩, True.intro⟩, step262092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173841 : Forces 13 101 12 [1,5,0,2,0,0,10,8,9,11,3,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step107552 : Forces 13 101 11 [1,5,0,2,0,0,10,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step173837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173838⟩, True.intro⟩, step173839⟩, step173840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107553 : Forces 13 101 11 [1,5,0,2,0,0,0,8,9,10,3,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step55722 : Forces 13 101 10 [1,5,0,2,0,0,0,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step107548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107549⟩, True.intro⟩, step107550⟩, step107551⟩, step107552⟩, True.intro⟩, True.intro⟩, step107553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107554 : Forces 13 101 11 [1,5,0,2,0,0,0,8,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step107555 : Forces 13 101 11 [1,5,10,2,0,0,0,8,0,9,3,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step107556 : Forces 13 101 11 [1,5,0,2,10,0,0,8,0,9,3,4] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step173842 : Forces 13 101 12 [1,5,0,2,0,10,0,8,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173843 : Forces 13 101 12 [1,5,11,2,0,10,0,8,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step173844 : Forces 13 101 12 [1,5,0,2,11,10,0,8,0,9,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730739439c82c518828c2),(2,p 0x39ce)] ?_
  decide +kernel

theorem step353053 : Forces 13 101 14 [1,5,0,2,0,10,11,8,0,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353054 : Forces 13 101 14 [1,5,13,2,0,10,11,8,0,9,3,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step405916 : Forces 13 101 15 [1,5,0,2,13,10,11,8,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405917 : Forces 13 101 15 [1,5,14,2,13,10,11,8,0,9,3,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step405918 : Forces 13 101 15 [1,5,0,2,13,10,11,8,14,9,3,4] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step353055 : Forces 13 101 14 [1,5,0,2,13,10,11,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step405916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353056 : Forces 13 101 14 [1,5,0,2,0,10,11,8,13,9,3,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step262094 : Forces 13 101 13 [1,5,0,2,0,10,11,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step353053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353054⟩, True.intro⟩, step353055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173845 : Forces 13 101 12 [1,5,0,2,0,10,11,8,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step262094
  decide +kernel

theorem step173846 : Forces 13 101 12 [1,5,0,2,0,10,0,8,11,9,3,4] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step107557 : Forces 13 101 11 [1,5,0,2,0,10,0,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step173842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173843⟩, True.intro⟩, step173844⟩, True.intro⟩, step173845⟩, True.intro⟩, step173846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173847 : Forces 13 101 12 [1,5,0,2,0,0,10,8,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step173848 : Forces 13 101 12 [1,5,11,2,0,0,10,8,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step173849 : Forces 13 101 12 [1,5,0,2,11,0,10,8,0,9,3,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a04a4e44731439882c518828c2),(1,p 0x94a4318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step353057 : Forces 13 101 14 [1,5,0,2,0,11,10,8,0,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353058 : Forces 13 101 14 [1,5,13,2,0,11,10,8,0,9,3,4] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step405919 : Forces 13 101 15 [1,5,0,2,13,11,10,8,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405920 : Forces 13 101 15 [1,5,14,2,13,11,10,8,0,9,3,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step405921 : Forces 13 101 15 [1,5,0,2,13,11,10,8,14,9,3,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step353059 : Forces 13 101 14 [1,5,0,2,13,11,10,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step405919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353060 : Forces 13 101 14 [1,5,0,2,0,11,10,8,13,9,3,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step262095 : Forces 13 101 13 [1,5,0,2,0,11,10,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step353057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353058⟩, True.intro⟩, step353059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173850 : Forces 13 101 12 [1,5,0,2,0,11,10,8,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step262095
  decide +kernel

theorem step173851 : Forces 13 101 12 [1,5,0,2,0,0,10,8,11,9,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step107558 : Forces 13 101 11 [1,5,0,2,0,0,10,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step173847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173848⟩, True.intro⟩, step173849⟩, step173850⟩, True.intro⟩, True.intro⟩, step173851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107559 : Forces 13 101 11 [1,5,0,2,0,0,0,8,10,9,3,4] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step55723 : Forces 13 101 10 [1,5,0,2,0,0,0,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step107554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107555⟩, True.intro⟩, step107556⟩, step107557⟩, step107558⟩, True.intro⟩, step107559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25169 : Forces 13 101 9 [1,5,0,2,0,0,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step55717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55718⟩, True.intro⟩, step55719⟩, step55720⟩, step55721⟩, True.intro⟩, step55722⟩, step55723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55724 : Forces 13 101 10 [1,5,0,2,0,0,0,0,8,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step55725 : Forces 13 101 10 [1,5,9,2,0,0,0,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534d11ca40a51852882942),(1,p 0x64c5249a689e3148),(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step55726 : Forces 13 101 10 [1,5,0,2,9,0,0,0,8,0,3,4] [] Required := by
  refine priced 9997 [(357,p 0x3262926554c8314418834518828c2),(714,p 0x3262925d344731439882c518828c2),(715,p 0xa52889e318c),(357,p 0x1e318c)] ?_
  decide +kernel

theorem step107560 : Forces 13 101 11 [1,5,0,2,0,9,0,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107561 : Forces 13 101 11 [1,5,10,2,0,9,0,0,8,0,3,4] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step107562 : Forces 13 101 11 [1,5,0,2,10,9,0,0,8,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x1931492e990730739439c82c518828c2),(1,p 0x294a2239ce),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step173852 : Forces 13 101 12 [1,5,0,2,0,9,10,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step173853 : Forces 13 101 12 [1,5,11,2,0,9,10,0,8,0,3,4] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step262096 : Forces 13 101 13 [1,5,0,2,11,9,10,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262097 : Forces 13 101 13 [1,5,12,2,11,9,10,0,8,0,3,4] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step262098 : Forces 13 101 13 [1,5,0,2,11,9,10,12,8,0,3,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step262099 : Forces 13 101 13 [1,5,0,2,11,9,10,0,8,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step173854 : Forces 13 101 12 [1,5,0,2,11,9,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step262096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262098⟩, True.intro⟩, step262099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173855 : Forces 13 101 12 [1,5,0,2,0,9,10,11,8,0,3,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step173856 : Forces 13 101 12 [1,5,0,2,0,9,10,0,8,11,3,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step107563 : Forces 13 101 11 [1,5,0,2,0,9,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step173852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173853⟩, True.intro⟩, step173854⟩, True.intro⟩, True.intro⟩, step173855⟩, True.intro⟩, step173856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173857 : Forces 13 101 12 [1,5,0,2,0,9,0,10,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173858 : Forces 13 101 12 [1,5,11,2,0,9,0,10,8,0,3,4] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step173859 : Forces 13 101 12 [1,5,0,2,11,9,0,10,8,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step262100 : Forces 13 101 13 [1,5,0,2,0,9,11,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262101 : Forces 13 101 13 [1,5,12,2,0,9,11,10,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step262102 : Forces 13 101 13 [1,5,0,2,12,9,11,10,8,0,3,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step262103 : Forces 13 101 13 [1,5,0,2,0,9,11,10,8,12,3,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step173860 : Forces 13 101 12 [1,5,0,2,0,9,11,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step262100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262101⟩, True.intro⟩, step262102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173861 : Forces 13 101 12 [1,5,0,2,0,9,0,10,8,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step107564 : Forces 13 101 11 [1,5,0,2,0,9,0,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step173857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173858⟩, True.intro⟩, step173859⟩, True.intro⟩, step173860⟩, True.intro⟩, True.intro⟩, step173861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107565 : Forces 13 101 11 [1,5,0,2,0,9,0,0,8,10,3,4] [] Required := by
  refine priced 7 [(1,p 0x5d320e61e39482c418820c2)] ?_
  decide +kernel

theorem step55727 : Forces 13 101 10 [1,5,0,2,0,9,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step107560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107561⟩, True.intro⟩, step107562⟩, True.intro⟩, step107563⟩, step107564⟩, True.intro⟩, step107565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107566 : Forces 13 101 11 [1,5,0,2,0,0,9,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step107567 : Forces 13 101 11 [1,5,10,2,0,0,9,0,8,0,3,4] [] Required := by
  refine priced 5 [(1,p 0x325a924c841c79a2948),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step107568 : Forces 13 101 11 [1,5,0,2,10,0,9,0,8,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x1931492e4a0e44731439882c518828c2),(1,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step173862 : Forces 13 101 12 [1,5,0,2,0,10,9,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step173863 : Forces 13 101 12 [1,5,11,2,0,10,9,0,8,0,3,4] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step262104 : Forces 13 101 13 [1,5,0,2,11,10,9,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262105 : Forces 13 101 13 [1,5,12,2,11,10,9,0,8,0,3,4] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step262106 : Forces 13 101 13 [1,5,0,2,11,10,9,12,8,0,3,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step262107 : Forces 13 101 13 [1,5,0,2,11,10,9,0,8,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step173864 : Forces 13 101 12 [1,5,0,2,11,10,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step262104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262106⟩, True.intro⟩, step262107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173865 : Forces 13 101 12 [1,5,0,2,0,10,9,11,8,0,3,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step173866 : Forces 13 101 12 [1,5,0,2,0,10,9,0,8,11,3,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step107569 : Forces 13 101 11 [1,5,0,2,0,10,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step173862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173863⟩, True.intro⟩, step173864⟩, True.intro⟩, True.intro⟩, step173865⟩, True.intro⟩, step173866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173867 : Forces 13 101 12 [1,5,0,2,0,0,9,10,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173868 : Forces 13 101 12 [1,5,11,2,0,0,9,10,8,0,3,4] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step173869 : Forces 13 101 12 [1,5,0,2,11,0,9,10,8,0,3,4] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step262108 : Forces 13 101 13 [1,5,0,2,0,11,9,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262109 : Forces 13 101 13 [1,5,12,2,0,11,9,10,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step353061 : Forces 13 101 14 [1,5,0,2,12,11,9,10,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step353062 : Forces 13 101 14 [1,5,13,2,12,11,9,10,8,0,3,4] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step353063 : Forces 13 101 14 [1,5,0,2,12,11,9,10,8,13,3,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step262110 : Forces 13 101 13 [1,5,0,2,12,11,9,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step353061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262111 : Forces 13 101 13 [1,5,0,2,0,11,9,10,8,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step173870 : Forces 13 101 12 [1,5,0,2,0,11,9,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step262108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262109⟩, True.intro⟩, step262110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173871 : Forces 13 101 12 [1,5,0,2,0,0,9,10,8,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step107570 : Forces 13 101 11 [1,5,0,2,0,0,9,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step173867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173868⟩, True.intro⟩, step173869⟩, step173870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107571 : Forces 13 101 11 [1,5,0,2,0,0,9,0,8,10,3,4] [] Required := by
  refine priced 7 [(1,p 0x5c941c89e39482c418820c2)] ?_
  decide +kernel

theorem step55728 : Forces 13 101 10 [1,5,0,2,0,0,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step107566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107567⟩, True.intro⟩, step107568⟩, step107569⟩, True.intro⟩, step107570⟩, True.intro⟩, step107571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107572 : Forces 13 101 11 [1,5,0,2,0,0,0,9,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step107573 : Forces 13 101 11 [1,5,10,2,0,0,0,9,8,0,3,4] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step107574 : Forces 13 101 11 [1,5,0,2,10,0,0,9,8,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step173872 : Forces 13 101 12 [1,5,0,2,0,10,0,9,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173873 : Forces 13 101 12 [1,5,11,2,0,10,0,9,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step173874 : Forces 13 101 12 [1,5,0,2,11,10,0,9,8,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step262112 : Forces 13 101 13 [1,5,0,2,0,10,11,9,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262113 : Forces 13 101 13 [1,5,12,2,0,10,11,9,8,0,3,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step262114 : Forces 13 101 13 [1,5,0,2,12,10,11,9,8,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262115 : Forces 13 101 13 [1,5,0,2,0,10,11,9,8,12,3,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step173875 : Forces 13 101 12 [1,5,0,2,0,10,11,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step262112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262113⟩, True.intro⟩, step262114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173876 : Forces 13 101 12 [1,5,0,2,0,10,0,9,8,11,3,4] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step107575 : Forces 13 101 11 [1,5,0,2,0,10,0,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step173872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173873⟩, True.intro⟩, step173874⟩, True.intro⟩, step173875⟩, True.intro⟩, True.intro⟩, step173876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173877 : Forces 13 101 12 [1,5,0,2,0,0,10,9,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173878 : Forces 13 101 12 [1,5,11,2,0,0,10,9,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step173879 : Forces 13 101 12 [1,5,0,2,11,0,10,9,8,0,3,4] [] Required := by
  refine priced 9998 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(345,p 0xc98a48c520528e4c8314418834518828c2),(344,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step262116 : Forces 13 101 13 [1,5,0,2,0,11,10,9,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262117 : Forces 13 101 13 [1,5,12,2,0,11,10,9,8,0,3,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step262118 : Forces 13 101 13 [1,5,0,2,12,11,10,9,8,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262119 : Forces 13 101 13 [1,5,0,2,0,11,10,9,8,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step173880 : Forces 13 101 12 [1,5,0,2,0,11,10,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step262116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262117⟩, True.intro⟩, step262118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173881 : Forces 13 101 12 [1,5,0,2,0,0,10,9,8,11,3,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step107576 : Forces 13 101 11 [1,5,0,2,0,0,10,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step173877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173878⟩, True.intro⟩, step173879⟩, step173880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107577 : Forces 13 101 11 [1,5,0,2,0,0,0,9,8,10,3,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step55729 : Forces 13 101 10 [1,5,0,2,0,0,0,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step107572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107573⟩, True.intro⟩, step107574⟩, step107575⟩, step107576⟩, True.intro⟩, True.intro⟩, step107577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55730 : Forces 13 101 10 [1,5,0,2,0,0,0,0,8,9,3,4] [] Required := by
  refine priced 7 [(1,p 0xba689e39482c418820c2)] ?_
  decide +kernel

theorem step25170 : Forces 13 101 9 [1,5,0,2,0,0,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step55724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55725⟩, True.intro⟩, step55726⟩, step55727⟩, step55728⟩, step55729⟩, True.intro⟩, step55730⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
