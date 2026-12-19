import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93914 : Forces 13 101 10 [3,1,0,0,0,6,0,8,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93915 : Forces 13 101 10 [3,1,9,0,0,6,0,8,0,0,2,5] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce7162108)] ?_
  decide +kernel

theorem step157791 : Forces 13 101 11 [3,1,0,9,0,6,0,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157792 : Forces 13 101 11 [3,1,10,9,0,6,0,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step240742 : Forces 13 101 12 [3,1,0,9,10,6,0,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step240743 : Forces 13 101 12 [3,1,11,9,10,6,0,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step240744 : Forces 13 101 12 [3,1,0,9,10,6,11,8,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step240745 : Forces 13 101 12 [3,1,0,9,10,6,0,8,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step336227 : Forces 13 101 13 [3,1,0,9,10,6,0,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step336228 : Forces 13 101 13 [3,1,12,9,10,6,0,8,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336229 : Forces 13 101 13 [3,1,0,9,10,6,12,8,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step336230 : Forces 13 101 13 [3,1,0,9,10,6,0,8,12,11,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step240746 : Forces 13 101 12 [3,1,0,9,10,6,0,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step336227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336229⟩, True.intro⟩, step336230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157793 : Forces 13 101 11 [3,1,0,9,10,6,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step240742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240744⟩, True.intro⟩, step240745⟩, step240746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240747 : Forces 13 101 12 [3,1,0,9,0,6,10,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step240748 : Forces 13 101 12 [3,1,11,9,0,6,10,8,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step336231 : Forces 13 101 13 [3,1,0,9,11,6,10,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336232 : Forces 13 101 13 [3,1,12,9,11,6,10,8,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336233 : Forces 13 101 13 [3,1,0,9,11,6,10,8,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step397343 : Forces 13 101 14 [3,1,0,9,11,6,10,8,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397344 : Forces 13 101 14 [3,1,13,9,11,6,10,8,0,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397345 : Forces 13 101 14 [3,1,0,9,11,6,10,8,13,12,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step336234 : Forces 13 101 13 [3,1,0,9,11,6,10,8,0,12,2,5] [] Required := by
  refine splitGap ?_ step397343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240749 : Forces 13 101 12 [3,1,0,9,11,6,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step336231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336233⟩, step336234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336235 : Forces 13 101 13 [3,1,0,9,0,6,10,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336236 : Forces 13 101 13 [3,1,12,9,0,6,10,8,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336237 : Forces 13 101 13 [3,1,0,9,12,6,10,8,11,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step336238 : Forces 13 101 13 [3,1,0,9,0,6,10,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240750 : Forces 13 101 12 [3,1,0,9,0,6,10,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step336235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336236⟩, True.intro⟩, step336237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240751 : Forces 13 101 12 [3,1,0,9,0,6,10,8,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step157794 : Forces 13 101 11 [3,1,0,9,0,6,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step240747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240748⟩, True.intro⟩, step240749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240750⟩, step240751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240752 : Forces 13 101 12 [3,1,0,9,0,6,0,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240753 : Forces 13 101 12 [3,1,11,9,0,6,0,8,10,0,2,5] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step336239 : Forces 13 101 13 [3,1,0,9,11,6,0,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step336240 : Forces 13 101 13 [3,1,12,9,11,6,0,8,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step336241 : Forces 13 101 13 [3,1,0,9,11,6,12,8,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step336242 : Forces 13 101 13 [3,1,0,9,11,6,0,8,10,12,2,5] [] Required := by
  refine priced 9999 [(667,p 0x992730839439c82c518828c2),(666,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step240754 : Forces 13 101 12 [3,1,0,9,11,6,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step336239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336241⟩, True.intro⟩, True.intro⟩, step336242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336243 : Forces 13 101 13 [3,1,0,9,0,6,11,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336244 : Forces 13 101 13 [3,1,12,9,0,6,11,8,10,0,2,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step336245 : Forces 13 101 13 [3,1,0,9,12,6,11,8,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step336246 : Forces 13 101 13 [3,1,0,9,0,6,11,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240755 : Forces 13 101 12 [3,1,0,9,0,6,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step336243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336244⟩, True.intro⟩, step336245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240756 : Forces 13 101 12 [3,1,0,9,0,6,0,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157795 : Forces 13 101 11 [3,1,0,9,0,6,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step240752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240753⟩, True.intro⟩, step240754⟩, True.intro⟩, step240755⟩, True.intro⟩, True.intro⟩, step240756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240757 : Forces 13 101 12 [3,1,0,9,0,6,0,8,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240758 : Forces 13 101 12 [3,1,11,9,0,6,0,8,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step240759 : Forces 13 101 12 [3,1,0,9,11,6,0,8,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step240760 : Forces 13 101 12 [3,1,0,9,0,6,11,8,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step240761 : Forces 13 101 12 [3,1,0,9,0,6,0,8,11,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157796 : Forces 13 101 11 [3,1,0,9,0,6,0,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step240757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240758⟩, True.intro⟩, step240759⟩, True.intro⟩, step240760⟩, True.intro⟩, step240761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93916 : Forces 13 101 10 [3,1,0,9,0,6,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step157791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157792⟩, True.intro⟩, step157793⟩, True.intro⟩, step157794⟩, True.intro⟩, step157795⟩, step157796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157797 : Forces 13 101 11 [3,1,0,0,9,6,0,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step157798 : Forces 13 101 11 [3,1,10,0,9,6,0,8,0,0,2,5] [] Required := by
  refine priced 10002 [(513,p 0x1964c4a0992730939478c41862083102),(1282,p 0xca64a504473982908),(769,p 0x2e992940739c2108),(257,p 0x94a439ce)] ?_
  decide +kernel

theorem step240762 : Forces 13 101 12 [3,1,0,10,9,6,0,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step240763 : Forces 13 101 12 [3,1,11,10,9,6,0,8,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step240764 : Forces 13 101 12 [3,1,0,10,9,6,11,8,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step240765 : Forces 13 101 12 [3,1,0,10,9,6,0,8,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step336247 : Forces 13 101 13 [3,1,0,10,9,6,0,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step336248 : Forces 13 101 13 [3,1,12,10,9,6,0,8,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336249 : Forces 13 101 13 [3,1,0,10,9,6,12,8,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step336250 : Forces 13 101 13 [3,1,0,10,9,6,0,8,12,11,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step240766 : Forces 13 101 12 [3,1,0,10,9,6,0,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step336247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336249⟩, True.intro⟩, step336250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157799 : Forces 13 101 11 [3,1,0,10,9,6,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step240762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240764⟩, True.intro⟩, step240765⟩, step240766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240767 : Forces 13 101 12 [3,1,0,0,9,6,10,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step240768 : Forces 13 101 12 [3,1,11,0,9,6,10,8,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step336251 : Forces 13 101 13 [3,1,0,11,9,6,10,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336252 : Forces 13 101 13 [3,1,12,11,9,6,10,8,0,0,2,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step336253 : Forces 13 101 13 [3,1,0,11,9,6,10,8,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step397346 : Forces 13 101 14 [3,1,0,11,9,6,10,8,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397347 : Forces 13 101 14 [3,1,13,11,9,6,10,8,0,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397348 : Forces 13 101 14 [3,1,0,11,9,6,10,8,13,12,2,5] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step336254 : Forces 13 101 13 [3,1,0,11,9,6,10,8,0,12,2,5] [] Required := by
  refine splitGap ?_ step397346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240769 : Forces 13 101 12 [3,1,0,11,9,6,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step336251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336253⟩, step336254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336255 : Forces 13 101 13 [3,1,0,0,9,6,10,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336256 : Forces 13 101 13 [3,1,12,0,9,6,10,8,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336257 : Forces 13 101 13 [3,1,0,12,9,6,10,8,11,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step336258 : Forces 13 101 13 [3,1,0,0,9,6,10,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240770 : Forces 13 101 12 [3,1,0,0,9,6,10,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step336255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336256⟩, step336257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240771 : Forces 13 101 12 [3,1,0,0,9,6,10,8,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step157800 : Forces 13 101 11 [3,1,0,0,9,6,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step240767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240768⟩, step240769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240770⟩, step240771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240772 : Forces 13 101 12 [3,1,0,0,9,6,0,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240773 : Forces 13 101 12 [3,1,11,0,9,6,0,8,10,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step336259 : Forces 13 101 13 [3,1,0,11,9,6,0,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step336260 : Forces 13 101 13 [3,1,12,11,9,6,0,8,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step336261 : Forces 13 101 13 [3,1,0,11,9,6,12,8,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step336262 : Forces 13 101 13 [3,1,0,11,9,6,0,8,10,12,2,5] [] Required := by
  refine priced 9999 [(667,p 0x992730839439c82c518828c2),(666,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step240774 : Forces 13 101 12 [3,1,0,11,9,6,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step336259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336261⟩, True.intro⟩, True.intro⟩, step336262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336263 : Forces 13 101 13 [3,1,0,0,9,6,11,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336264 : Forces 13 101 13 [3,1,12,0,9,6,11,8,10,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0xb5282108)] ?_
  decide +kernel

theorem step336265 : Forces 13 101 13 [3,1,0,12,9,6,11,8,10,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step336266 : Forces 13 101 13 [3,1,0,0,9,6,11,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240775 : Forces 13 101 12 [3,1,0,0,9,6,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step336263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336264⟩, step336265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240776 : Forces 13 101 12 [3,1,0,0,9,6,0,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157801 : Forces 13 101 11 [3,1,0,0,9,6,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step240772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240773⟩, step240774⟩, True.intro⟩, True.intro⟩, step240775⟩, True.intro⟩, True.intro⟩, step240776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240777 : Forces 13 101 12 [3,1,0,0,9,6,0,8,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step240778 : Forces 13 101 12 [3,1,11,0,9,6,0,8,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step397349 : Forces 13 101 14 [3,1,0,11,9,6,0,8,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step397350 : Forces 13 101 14 [3,1,13,11,9,6,0,8,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429629 : Forces 13 101 15 [3,1,0,11,9,6,13,8,0,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429630 : Forces 13 101 15 [3,1,14,11,9,6,13,8,0,10,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step429631 : Forces 13 101 15 [3,1,0,11,9,6,13,8,14,10,2,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step397351 : Forces 13 101 14 [3,1,0,11,9,6,13,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step429629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429632 : Forces 13 101 15 [3,1,0,11,9,6,0,8,13,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step429633 : Forces 13 101 15 [3,1,14,11,9,6,0,8,13,10,2,5] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step429634 : Forces 13 101 15 [3,1,0,11,9,6,14,8,13,10,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step397352 : Forces 13 101 14 [3,1,0,11,9,6,0,8,13,10,2,5] [] Required := by
  refine splitGap ?_ step429632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336267 : Forces 13 101 13 [3,1,0,11,9,6,0,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step397349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397351⟩, True.intro⟩, step397352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240779 : Forces 13 101 12 [3,1,0,11,9,6,0,8,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step336267
  decide +kernel

theorem step240780 : Forces 13 101 12 [3,1,0,0,9,6,11,8,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step240781 : Forces 13 101 12 [3,1,0,0,9,6,0,8,11,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157802 : Forces 13 101 11 [3,1,0,0,9,6,0,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step240777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240778⟩, step240779⟩, True.intro⟩, True.intro⟩, step240780⟩, True.intro⟩, step240781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93917 : Forces 13 101 10 [3,1,0,0,9,6,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step157797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157798⟩, step157799⟩, True.intro⟩, True.intro⟩, step157800⟩, True.intro⟩, step157801⟩, step157802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157803 : Forces 13 101 11 [3,1,0,0,0,6,9,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step157804 : Forces 13 101 11 [3,1,10,0,0,6,9,8,0,0,2,5] [] Required := by
  refine priced 10000 [(1034,p 0xcb24a5025271e68841842082102),(345,p 0xca64a5025271e58841842082102),(690,p 0x65325281a2908),(690,p 0x55325281a2108)] ?_
  decide +kernel

theorem step240782 : Forces 13 101 12 [3,1,0,10,0,6,9,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step240783 : Forces 13 101 12 [3,1,11,10,0,6,9,8,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step240784 : Forces 13 101 12 [3,1,0,10,11,6,9,8,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step336268 : Forces 13 101 13 [3,1,0,10,0,6,9,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336269 : Forces 13 101 13 [3,1,12,10,0,6,9,8,11,0,2,5] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step336270 : Forces 13 101 13 [3,1,0,10,12,6,9,8,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336271 : Forces 13 101 13 [3,1,0,10,0,6,9,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240785 : Forces 13 101 12 [3,1,0,10,0,6,9,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step336268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336269⟩, True.intro⟩, step336270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336272 : Forces 13 101 13 [3,1,0,10,0,6,9,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step336273 : Forces 13 101 13 [3,1,12,10,0,6,9,8,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336274 : Forces 13 101 13 [3,1,0,10,12,6,9,8,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step336275 : Forces 13 101 13 [3,1,0,10,0,6,9,8,12,11,2,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step240786 : Forces 13 101 12 [3,1,0,10,0,6,9,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step336272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336273⟩, True.intro⟩, step336274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157805 : Forces 13 101 11 [3,1,0,10,0,6,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step240782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240783⟩, True.intro⟩, step240784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240785⟩, step240786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240787 : Forces 13 101 12 [3,1,0,0,10,6,9,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step240788 : Forces 13 101 12 [3,1,11,0,10,6,9,8,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336276 : Forces 13 101 13 [3,1,0,11,10,6,9,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336277 : Forces 13 101 13 [3,1,12,11,10,6,9,8,0,0,2,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step397353 : Forces 13 101 14 [3,1,0,11,10,6,9,8,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397354 : Forces 13 101 14 [3,1,13,11,10,6,9,8,12,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step397355 : Forces 13 101 14 [3,1,0,11,10,6,9,8,12,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step336278 : Forces 13 101 13 [3,1,0,11,10,6,9,8,12,0,2,5] [] Required := by
  refine splitGap ?_ step397353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397356 : Forces 13 101 14 [3,1,0,11,10,6,9,8,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397357 : Forces 13 101 14 [3,1,13,11,10,6,9,8,0,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397358 : Forces 13 101 14 [3,1,0,11,10,6,9,8,13,12,2,5] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step336279 : Forces 13 101 13 [3,1,0,11,10,6,9,8,0,12,2,5] [] Required := by
  refine splitGap ?_ step397356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240789 : Forces 13 101 12 [3,1,0,11,10,6,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step336276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336278⟩, step336279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336280 : Forces 13 101 13 [3,1,0,0,10,6,9,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336281 : Forces 13 101 13 [3,1,12,0,10,6,9,8,11,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step336282 : Forces 13 101 13 [3,1,0,12,10,6,9,8,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336283 : Forces 13 101 13 [3,1,0,0,10,6,9,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240790 : Forces 13 101 12 [3,1,0,0,10,6,9,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step336280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336281⟩, step336282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240791 : Forces 13 101 12 [3,1,0,0,10,6,9,8,0,11,2,5] [] Required := by
  refine priced 10000 [(1667,p 0xb92940d1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step157806 : Forces 13 101 11 [3,1,0,0,10,6,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step240787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240788⟩, step240789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240790⟩, step240791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240792 : Forces 13 101 12 [3,1,0,0,0,6,9,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step240793 : Forces 13 101 12 [3,1,11,0,0,6,9,8,10,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336284 : Forces 13 101 13 [3,1,0,11,0,6,9,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336285 : Forces 13 101 13 [3,1,12,11,0,6,9,8,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step336286 : Forces 13 101 13 [3,1,0,11,12,6,9,8,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step336287 : Forces 13 101 13 [3,1,0,11,0,6,9,8,10,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step240794 : Forces 13 101 12 [3,1,0,11,0,6,9,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step336284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336285⟩, True.intro⟩, step336286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240795 : Forces 13 101 12 [3,1,0,0,11,6,9,8,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step240796 : Forces 13 101 12 [3,1,0,0,0,6,9,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157807 : Forces 13 101 11 [3,1,0,0,0,6,9,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step240792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240793⟩, step240794⟩, step240795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157808 : Forces 13 101 11 [3,1,0,0,0,6,9,8,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step93918 : Forces 13 101 10 [3,1,0,0,0,6,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step157803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157804⟩, step157805⟩, step157806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157807⟩, step157808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157809 : Forces 13 101 11 [3,1,0,0,0,6,0,8,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step336288 : Forces 13 101 13 [3,1,10,0,0,6,0,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step336289 : Forces 13 101 13 [3,1,10,12,0,6,0,8,9,0,2,5] [] Required := by
  refine priced 10003 [(417,p 0xc98a48c520992731118a40c51862882942),(1250,p 0xc96a49120e61a2948),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step336290 : Forces 13 101 13 [3,1,10,0,12,6,0,8,9,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x16a50739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step336291 : Forces 13 101 13 [3,1,10,0,0,6,12,8,9,0,2,5] [] Required := by
  refine priced 10000 [(1111,p 0x192d491a58841842082102),(2222,p 0x2d4a1a2108),(2223,p 0x162108)] ?_
  decide +kernel

theorem step336292 : Forces 13 101 13 [3,1,10,0,0,6,0,8,9,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step240797 : Forces 13 101 12 [3,1,10,0,0,6,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step336288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step336289⟩, step336290⟩, True.intro⟩, step336291⟩, True.intro⟩, True.intro⟩, step336292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157810 : Forces 13 101 11 [3,1,10,0,0,6,0,8,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step240797
  decide +kernel

theorem step240798 : Forces 13 101 12 [3,1,0,10,0,6,0,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240799 : Forces 13 101 12 [3,1,11,10,0,6,0,8,9,0,2,5] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step240800 : Forces 13 101 12 [3,1,0,10,11,6,0,8,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step240801 : Forces 13 101 12 [3,1,0,10,0,6,11,8,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step240802 : Forces 13 101 12 [3,1,0,10,0,6,0,8,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157811 : Forces 13 101 11 [3,1,0,10,0,6,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step240798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240799⟩, True.intro⟩, step240800⟩, True.intro⟩, step240801⟩, True.intro⟩, True.intro⟩, step240802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240803 : Forces 13 101 12 [3,1,0,0,10,6,0,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240804 : Forces 13 101 12 [3,1,11,0,10,6,0,8,9,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0xc98a48c520992730839478c41862082902),(2000,p 0x5a943c73982108)] ?_
  decide +kernel

theorem step336293 : Forces 13 101 13 [3,1,0,11,10,6,0,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step336294 : Forces 13 101 13 [3,1,12,11,10,6,0,8,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step336295 : Forces 13 101 13 [3,1,0,11,10,6,12,8,9,0,2,5] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0x64c52462902c518820c2)] ?_
  decide +kernel

theorem step336296 : Forces 13 101 13 [3,1,0,11,10,6,0,8,9,12,2,5] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step240805 : Forces 13 101 12 [3,1,0,11,10,6,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step336293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336295⟩, True.intro⟩, True.intro⟩, step336296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240806 : Forces 13 101 12 [3,1,0,0,10,6,11,8,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step240807 : Forces 13 101 12 [3,1,0,0,10,6,0,8,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157812 : Forces 13 101 11 [3,1,0,0,10,6,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step240803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240804⟩, step240805⟩, True.intro⟩, True.intro⟩, step240806⟩, True.intro⟩, True.intro⟩, step240807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240808 : Forces 13 101 12 [3,1,0,0,0,6,10,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step240809 : Forces 13 101 12 [3,1,11,0,0,6,10,8,9,0,2,5] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step336297 : Forces 13 101 13 [3,1,0,11,0,6,10,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336298 : Forces 13 101 13 [3,1,12,11,0,6,10,8,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step336299 : Forces 13 101 13 [3,1,0,11,12,6,10,8,9,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step336300 : Forces 13 101 13 [3,1,0,11,0,6,10,8,9,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step240810 : Forces 13 101 12 [3,1,0,11,0,6,10,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step336297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336298⟩, True.intro⟩, step336299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240811 : Forces 13 101 12 [3,1,0,0,11,6,10,8,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step240812 : Forces 13 101 12 [3,1,0,0,0,6,10,8,9,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step157813 : Forces 13 101 11 [3,1,0,0,0,6,10,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step240808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240809⟩, step240810⟩, step240811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157814 : Forces 13 101 11 [3,1,0,0,0,6,0,8,9,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93919 : Forces 13 101 10 [3,1,0,0,0,6,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step157809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157810⟩, step157811⟩, step157812⟩, True.intro⟩, step157813⟩, True.intro⟩, True.intro⟩, step157814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157815 : Forces 13 101 11 [3,1,0,0,0,6,0,8,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step157816 : Forces 13 101 11 [3,1,10,0,0,6,0,8,0,9,2,5] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step157817 : Forces 13 101 11 [3,1,0,10,0,6,0,8,0,9,2,5] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step157818 : Forces 13 101 11 [3,1,0,0,10,6,0,8,0,9,2,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step157819 : Forces 13 101 11 [3,1,0,0,0,6,10,8,0,9,2,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step157820 : Forces 13 101 11 [3,1,0,0,0,6,0,8,10,9,2,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93920 : Forces 13 101 10 [3,1,0,0,0,6,0,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step157815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157816⟩, step157817⟩, step157818⟩, True.intro⟩, step157819⟩, True.intro⟩, step157820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45786 : Forces 13 101 9 [3,1,0,0,0,6,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step93914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93915⟩, step93916⟩, step93917⟩, True.intro⟩, step93918⟩, True.intro⟩, step93919⟩, step93920⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
