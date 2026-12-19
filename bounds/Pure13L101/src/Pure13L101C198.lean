import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24643 : Forces 13 101 9 [1,2,0,0,0,7,0,6,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24644 : Forces 13 101 9 [1,2,8,0,0,7,0,6,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce7162108)] ?_
  decide +kernel

theorem step106767 : Forces 13 101 11 [1,2,0,8,0,7,0,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106768 : Forces 13 101 11 [1,2,10,8,0,7,0,6,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step173029 : Forces 13 101 12 [1,2,0,8,10,7,0,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step173030 : Forces 13 101 12 [1,2,11,8,10,7,0,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step173031 : Forces 13 101 12 [1,2,0,8,10,7,11,6,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step173032 : Forces 13 101 12 [1,2,0,8,10,7,0,6,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step261052 : Forces 13 101 13 [1,2,0,8,10,7,0,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step261053 : Forces 13 101 13 [1,2,12,8,10,7,0,6,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step261054 : Forces 13 101 13 [1,2,0,8,10,7,12,6,0,11,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step261055 : Forces 13 101 13 [1,2,0,8,10,7,0,6,12,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step173033 : Forces 13 101 12 [1,2,0,8,10,7,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step261052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261054⟩, True.intro⟩, step261055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106769 : Forces 13 101 11 [1,2,0,8,10,7,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step173029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173031⟩, True.intro⟩, step173032⟩, step173033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173034 : Forces 13 101 12 [1,2,0,8,0,7,10,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173035 : Forces 13 101 12 [1,2,11,8,0,7,10,6,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948),(1,p 0x154c94a0314a)] ?_
  decide +kernel

theorem step261056 : Forces 13 101 13 [1,2,0,8,11,7,10,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step261057 : Forces 13 101 13 [1,2,12,8,11,7,10,6,0,0,5,4] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step261058 : Forces 13 101 13 [1,2,0,8,11,7,10,6,12,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step261059 : Forces 13 101 13 [1,2,0,8,11,7,10,6,0,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step173036 : Forces 13 101 12 [1,2,0,8,11,7,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step261056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261058⟩, step261059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173037 : Forces 13 101 12 [1,2,0,8,0,7,10,6,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step173038 : Forces 13 101 12 [1,2,0,8,0,7,10,6,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106770 : Forces 13 101 11 [1,2,0,8,0,7,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step173034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173035⟩, True.intro⟩, step173036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173037⟩, step173038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173039 : Forces 13 101 12 [1,2,0,8,0,7,0,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step261060 : Forces 13 101 13 [1,2,11,8,0,7,0,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step261061 : Forces 13 101 13 [1,2,11,8,12,7,0,6,10,0,5,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step261062 : Forces 13 101 13 [1,2,11,8,0,7,12,6,10,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step261063 : Forces 13 101 13 [1,2,11,8,0,7,0,6,10,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step173040 : Forces 13 101 12 [1,2,11,8,0,7,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261061⟩, True.intro⟩, step261062⟩, True.intro⟩, True.intro⟩, step261063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261064 : Forces 13 101 13 [1,2,0,8,11,7,0,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261065 : Forces 13 101 13 [1,2,12,8,11,7,0,6,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step261066 : Forces 13 101 13 [1,2,0,8,11,7,12,6,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step352382 : Forces 13 101 14 [1,2,0,8,11,7,0,6,10,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step352383 : Forces 13 101 14 [1,2,13,8,11,7,0,6,10,12,5,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step352384 : Forces 13 101 14 [1,2,0,8,11,7,13,6,10,12,5,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step261067 : Forces 13 101 13 [1,2,0,8,11,7,0,6,10,12,5,4] [] Required := by
  refine splitGap ?_ step352382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173041 : Forces 13 101 12 [1,2,0,8,11,7,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261066⟩, True.intro⟩, True.intro⟩, step261067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261068 : Forces 13 101 13 [1,2,0,8,0,7,11,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261069 : Forces 13 101 13 [1,2,12,8,0,7,11,6,10,0,5,4] [] Required := by
  refine priced 4 [(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step261070 : Forces 13 101 13 [1,2,0,8,12,7,11,6,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step261071 : Forces 13 101 13 [1,2,0,8,0,7,11,6,10,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173042 : Forces 13 101 12 [1,2,0,8,0,7,11,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261069⟩, True.intro⟩, step261070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173043 : Forces 13 101 12 [1,2,0,8,0,7,0,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106771 : Forces 13 101 11 [1,2,0,8,0,7,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step173039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173040⟩, True.intro⟩, step173041⟩, True.intro⟩, step173042⟩, True.intro⟩, True.intro⟩, step173043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173044 : Forces 13 101 12 [1,2,0,8,0,7,0,6,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173045 : Forces 13 101 12 [1,2,11,8,0,7,0,6,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step173046 : Forces 13 101 12 [1,2,0,8,11,7,0,6,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step261072 : Forces 13 101 13 [1,2,0,8,0,7,11,6,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step261073 : Forces 13 101 13 [1,2,12,8,0,7,11,6,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step261074 : Forces 13 101 13 [1,2,0,8,12,7,11,6,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step261075 : Forces 13 101 13 [1,2,0,8,0,7,11,6,12,10,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step173047 : Forces 13 101 12 [1,2,0,8,0,7,11,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step261072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261073⟩, True.intro⟩, step261074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261076 : Forces 13 101 13 [1,2,0,8,0,7,0,6,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step261077 : Forces 13 101 13 [1,2,12,8,0,7,0,6,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step261078 : Forces 13 101 13 [1,2,0,8,12,7,0,6,11,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step261079 : Forces 13 101 13 [1,2,0,8,0,7,12,6,11,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step173048 : Forces 13 101 12 [1,2,0,8,0,7,0,6,11,10,5,4] [] Required := by
  refine splitGap ?_ step261076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261077⟩, True.intro⟩, step261078⟩, True.intro⟩, step261079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106772 : Forces 13 101 11 [1,2,0,8,0,7,0,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step173044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173045⟩, True.intro⟩, step173046⟩, True.intro⟩, step173047⟩, True.intro⟩, step173048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55045 : Forces 13 101 10 [1,2,0,8,0,7,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step106767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106768⟩, True.intro⟩, step106769⟩, True.intro⟩, step106770⟩, True.intro⟩, step106771⟩, step106772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24645 : Forces 13 101 9 [1,2,0,8,0,7,0,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55045
  decide +kernel

theorem step106773 : Forces 13 101 11 [1,2,0,0,8,7,0,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step106774 : Forces 13 101 11 [1,2,10,0,8,7,0,6,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step173049 : Forces 13 101 12 [1,2,0,10,8,7,0,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step173050 : Forces 13 101 12 [1,2,11,10,8,7,0,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step173051 : Forces 13 101 12 [1,2,0,10,8,7,11,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step261080 : Forces 13 101 13 [1,2,0,10,8,7,0,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261081 : Forces 13 101 13 [1,2,12,10,8,7,0,6,11,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step261082 : Forces 13 101 13 [1,2,0,10,8,7,12,6,11,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step261083 : Forces 13 101 13 [1,2,0,10,8,7,0,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step173052 : Forces 13 101 12 [1,2,0,10,8,7,0,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step261080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261082⟩, True.intro⟩, True.intro⟩, step261083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261084 : Forces 13 101 13 [1,2,0,10,8,7,0,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step261085 : Forces 13 101 13 [1,2,12,10,8,7,0,6,0,11,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step261086 : Forces 13 101 13 [1,2,0,10,8,7,12,6,0,11,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step261087 : Forces 13 101 13 [1,2,0,10,8,7,0,6,12,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step173053 : Forces 13 101 12 [1,2,0,10,8,7,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step261084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261086⟩, True.intro⟩, step261087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106775 : Forces 13 101 11 [1,2,0,10,8,7,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step173049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173051⟩, True.intro⟩, step173052⟩, step173053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173054 : Forces 13 101 12 [1,2,0,0,8,7,10,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step173055 : Forces 13 101 12 [1,2,11,0,8,7,10,6,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step261088 : Forces 13 101 13 [1,2,0,11,8,7,10,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step261089 : Forces 13 101 13 [1,2,12,11,8,7,10,6,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step352385 : Forces 13 101 14 [1,2,0,11,8,7,10,6,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352386 : Forces 13 101 14 [1,2,13,11,8,7,10,6,12,0,5,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step352387 : Forces 13 101 14 [1,2,0,11,8,7,10,6,12,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step261090 : Forces 13 101 13 [1,2,0,11,8,7,10,6,12,0,5,4] [] Required := by
  refine splitGap ?_ step352385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261091 : Forces 13 101 13 [1,2,0,11,8,7,10,6,0,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step173056 : Forces 13 101 12 [1,2,0,11,8,7,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step261088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261090⟩, step261091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173057 : Forces 13 101 12 [1,2,0,0,8,7,10,6,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step173058 : Forces 13 101 12 [1,2,0,0,8,7,10,6,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106776 : Forces 13 101 11 [1,2,0,0,8,7,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step173054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173055⟩, step173056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173057⟩, step173058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173059 : Forces 13 101 12 [1,2,0,0,8,7,0,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step173060 : Forces 13 101 12 [1,2,11,0,8,7,0,6,10,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step261092 : Forces 13 101 13 [1,2,0,11,8,7,0,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261093 : Forces 13 101 13 [1,2,12,11,8,7,0,6,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step261094 : Forces 13 101 13 [1,2,0,11,8,7,12,6,10,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step352388 : Forces 13 101 14 [1,2,0,11,8,7,0,6,10,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step352389 : Forces 13 101 14 [1,2,13,11,8,7,0,6,10,12,5,4] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step352390 : Forces 13 101 14 [1,2,0,11,8,7,13,6,10,12,5,4] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step261095 : Forces 13 101 13 [1,2,0,11,8,7,0,6,10,12,5,4] [] Required := by
  refine splitGap ?_ step352388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173061 : Forces 13 101 12 [1,2,0,11,8,7,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261094⟩, True.intro⟩, True.intro⟩, step261095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261096 : Forces 13 101 13 [1,2,0,0,8,7,11,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261097 : Forces 13 101 13 [1,2,12,0,8,7,11,6,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step261098 : Forces 13 101 13 [1,2,0,12,8,7,11,6,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step261099 : Forces 13 101 13 [1,2,0,0,8,7,11,6,10,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173062 : Forces 13 101 12 [1,2,0,0,8,7,11,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261097⟩, step261098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173063 : Forces 13 101 12 [1,2,0,0,8,7,0,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106777 : Forces 13 101 11 [1,2,0,0,8,7,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step173059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173060⟩, step173061⟩, True.intro⟩, True.intro⟩, step173062⟩, True.intro⟩, True.intro⟩, step173063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106778 : Forces 13 101 11 [1,2,0,0,8,7,0,6,0,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step55046 : Forces 13 101 10 [1,2,0,0,8,7,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step106773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106774⟩, step106775⟩, True.intro⟩, True.intro⟩, step106776⟩, True.intro⟩, step106777⟩, step106778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24646 : Forces 13 101 9 [1,2,0,0,8,7,0,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55046
  decide +kernel

theorem step106779 : Forces 13 101 11 [1,2,0,0,0,7,8,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step106780 : Forces 13 101 11 [1,2,10,0,0,7,8,6,0,0,5,4] [] Required := by
  refine priced 10001 [(1667,p 0xcaa4a5025271e58841842082102),(1666,p 0x55325281a2108)] ?_
  decide +kernel

theorem step173064 : Forces 13 101 12 [1,2,0,10,0,7,8,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173065 : Forces 13 101 12 [1,2,11,10,0,7,8,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step173066 : Forces 13 101 12 [1,2,0,10,11,7,8,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step261100 : Forces 13 101 13 [1,2,0,10,0,7,8,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261101 : Forces 13 101 13 [1,2,12,10,0,7,8,6,11,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step352391 : Forces 13 101 14 [1,2,0,10,12,7,8,6,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352392 : Forces 13 101 14 [1,2,13,10,12,7,8,6,11,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step352393 : Forces 13 101 14 [1,2,0,10,12,7,8,6,11,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step261102 : Forces 13 101 13 [1,2,0,10,12,7,8,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step352391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261103 : Forces 13 101 13 [1,2,0,10,0,7,8,6,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step173067 : Forces 13 101 12 [1,2,0,10,0,7,8,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step261100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261101⟩, True.intro⟩, step261102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261104 : Forces 13 101 13 [1,2,0,10,0,7,8,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step261105 : Forces 13 101 13 [1,2,12,10,0,7,8,6,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352394 : Forces 13 101 14 [1,2,0,10,12,7,8,6,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step352395 : Forces 13 101 14 [1,2,13,10,12,7,8,6,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352396 : Forces 13 101 14 [1,2,0,10,12,7,8,6,13,11,5,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step261106 : Forces 13 101 13 [1,2,0,10,12,7,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step352394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261107 : Forces 13 101 13 [1,2,0,10,0,7,8,6,12,11,5,4] [] Required := by
  refine priced 9996 [(185,p 0x26414834618830c2),(741,p 0x22314824418820c2),(555,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step173068 : Forces 13 101 12 [1,2,0,10,0,7,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step261104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261105⟩, True.intro⟩, step261106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106781 : Forces 13 101 11 [1,2,0,10,0,7,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step173064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173065⟩, True.intro⟩, step173066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173067⟩, step173068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173069 : Forces 13 101 12 [1,2,0,0,10,7,8,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step173070 : Forces 13 101 12 [1,2,11,0,10,7,8,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step173071 : Forces 13 101 12 [1,2,0,11,10,7,8,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step173072 : Forces 13 101 12 [1,2,0,0,10,7,8,6,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step261108 : Forces 13 101 13 [1,2,0,0,10,7,8,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step261109 : Forces 13 101 13 [1,2,12,0,10,7,8,6,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352397 : Forces 13 101 14 [1,2,0,12,10,7,8,6,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step352398 : Forces 13 101 14 [1,2,13,12,10,7,8,6,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352399 : Forces 13 101 14 [1,2,0,12,10,7,8,6,13,11,5,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step261110 : Forces 13 101 13 [1,2,0,12,10,7,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step352397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261111 : Forces 13 101 13 [1,2,0,0,10,7,8,6,12,11,5,4] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step173073 : Forces 13 101 12 [1,2,0,0,10,7,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step261108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261109⟩, step261110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106782 : Forces 13 101 11 [1,2,0,0,10,7,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step173069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173070⟩, step173071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173072⟩, step173073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173074 : Forces 13 101 12 [1,2,0,0,0,7,8,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step173075 : Forces 13 101 12 [1,2,11,0,0,7,8,6,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step261112 : Forces 13 101 13 [1,2,0,11,0,7,8,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261113 : Forces 13 101 13 [1,2,12,11,0,7,8,6,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352400 : Forces 13 101 14 [1,2,0,11,12,7,8,6,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352401 : Forces 13 101 14 [1,2,13,11,12,7,8,6,10,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step352402 : Forces 13 101 14 [1,2,0,11,12,7,8,6,10,13,5,4] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step261114 : Forces 13 101 13 [1,2,0,11,12,7,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step352400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261115 : Forces 13 101 13 [1,2,0,11,0,7,8,6,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step173076 : Forces 13 101 12 [1,2,0,11,0,7,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261113⟩, True.intro⟩, step261114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261116 : Forces 13 101 13 [1,2,0,0,11,7,8,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261117 : Forces 13 101 13 [1,2,12,0,11,7,8,6,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352403 : Forces 13 101 14 [1,2,0,12,11,7,8,6,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352404 : Forces 13 101 14 [1,2,13,12,11,7,8,6,10,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step352405 : Forces 13 101 14 [1,2,0,12,11,7,8,6,10,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step261118 : Forces 13 101 13 [1,2,0,12,11,7,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step352403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261119 : Forces 13 101 13 [1,2,0,0,11,7,8,6,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step173077 : Forces 13 101 12 [1,2,0,0,11,7,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261117⟩, step261118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173078 : Forces 13 101 12 [1,2,0,0,0,7,8,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106783 : Forces 13 101 11 [1,2,0,0,0,7,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step173074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173075⟩, step173076⟩, step173077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106784 : Forces 13 101 11 [1,2,0,0,0,7,8,6,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step55047 : Forces 13 101 10 [1,2,0,0,0,7,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step106779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106780⟩, step106781⟩, step106782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106783⟩, step106784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24647 : Forces 13 101 9 [1,2,0,0,0,7,8,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55047
  decide +kernel

theorem step106785 : Forces 13 101 11 [1,2,0,0,0,7,0,6,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step106786 : Forces 13 101 11 [1,2,10,0,0,7,0,6,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step173079 : Forces 13 101 12 [1,2,0,10,0,7,0,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173080 : Forces 13 101 12 [1,2,11,10,0,7,0,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261120 : Forces 13 101 13 [1,2,0,10,11,7,0,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261121 : Forces 13 101 13 [1,2,12,10,11,7,0,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step261122 : Forces 13 101 13 [1,2,0,10,11,7,12,6,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step261123 : Forces 13 101 13 [1,2,0,10,11,7,0,6,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step173081 : Forces 13 101 12 [1,2,0,10,11,7,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step261120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261122⟩, True.intro⟩, True.intro⟩, step261123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261124 : Forces 13 101 13 [1,2,0,10,0,7,11,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261125 : Forces 13 101 13 [1,2,12,10,0,7,11,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352406 : Forces 13 101 14 [1,2,0,10,12,7,11,6,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352407 : Forces 13 101 14 [1,2,13,10,12,7,11,6,8,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step352408 : Forces 13 101 14 [1,2,0,10,12,7,11,6,8,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step261126 : Forces 13 101 13 [1,2,0,10,12,7,11,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step352406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261127 : Forces 13 101 13 [1,2,0,10,0,7,11,6,8,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173082 : Forces 13 101 12 [1,2,0,10,0,7,11,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step261124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261125⟩, True.intro⟩, step261126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173083 : Forces 13 101 12 [1,2,0,10,0,7,0,6,8,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106787 : Forces 13 101 11 [1,2,0,10,0,7,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step173079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173080⟩, True.intro⟩, step173081⟩, True.intro⟩, step173082⟩, True.intro⟩, True.intro⟩, step173083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173084 : Forces 13 101 12 [1,2,0,0,10,7,0,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step173085 : Forces 13 101 12 [1,2,11,0,10,7,0,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261128 : Forces 13 101 13 [1,2,0,11,10,7,0,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261129 : Forces 13 101 13 [1,2,12,11,10,7,0,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352409 : Forces 13 101 14 [1,2,0,11,10,7,12,6,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352410 : Forces 13 101 14 [1,2,13,11,10,7,12,6,8,0,5,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step352411 : Forces 13 101 14 [1,2,0,11,10,7,12,6,8,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step261130 : Forces 13 101 13 [1,2,0,11,10,7,12,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step352409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261131 : Forces 13 101 13 [1,2,0,11,10,7,0,6,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step173086 : Forces 13 101 12 [1,2,0,11,10,7,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step261128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261130⟩, True.intro⟩, True.intro⟩, step261131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173087 : Forces 13 101 12 [1,2,0,0,10,7,11,6,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step173088 : Forces 13 101 12 [1,2,0,0,10,7,0,6,8,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step106788 : Forces 13 101 11 [1,2,0,0,10,7,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step173084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173085⟩, step173086⟩, True.intro⟩, True.intro⟩, step173087⟩, True.intro⟩, True.intro⟩, step173088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173089 : Forces 13 101 12 [1,2,0,0,0,7,10,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step173090 : Forces 13 101 12 [1,2,11,0,0,7,10,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261132 : Forces 13 101 13 [1,2,0,11,0,7,10,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261133 : Forces 13 101 13 [1,2,12,11,0,7,10,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step261134 : Forces 13 101 13 [1,2,0,11,12,7,10,6,8,0,5,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step261135 : Forces 13 101 13 [1,2,0,11,0,7,10,6,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step173091 : Forces 13 101 12 [1,2,0,11,0,7,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step261132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261133⟩, True.intro⟩, step261134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261136 : Forces 13 101 13 [1,2,0,0,11,7,10,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261137 : Forces 13 101 13 [1,2,12,0,11,7,10,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step261138 : Forces 13 101 13 [1,2,0,12,11,7,10,6,8,0,5,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step261139 : Forces 13 101 13 [1,2,0,0,11,7,10,6,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step173092 : Forces 13 101 12 [1,2,0,0,11,7,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step261136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261137⟩, step261138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173093 : Forces 13 101 12 [1,2,0,0,0,7,10,6,8,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106789 : Forces 13 101 11 [1,2,0,0,0,7,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step173089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173090⟩, step173091⟩, step173092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106790 : Forces 13 101 11 [1,2,0,0,0,7,0,6,8,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step55048 : Forces 13 101 10 [1,2,0,0,0,7,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step106785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106786⟩, step106787⟩, step106788⟩, True.intro⟩, step106789⟩, True.intro⟩, True.intro⟩, step106790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24648 : Forces 13 101 9 [1,2,0,0,0,7,0,6,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55048
  decide +kernel

theorem step106791 : Forces 13 101 11 [1,2,0,0,0,7,0,6,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step106792 : Forces 13 101 11 [1,2,10,0,0,7,0,6,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step173094 : Forces 13 101 12 [1,2,0,10,0,7,0,6,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173095 : Forces 13 101 12 [1,2,11,10,0,7,0,6,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step261140 : Forces 13 101 13 [1,2,0,10,11,7,0,6,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step261141 : Forces 13 101 13 [1,2,12,10,11,7,0,6,0,8,5,4] [] Required := by
  refine priced 1 [(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step261142 : Forces 13 101 13 [1,2,0,10,11,7,12,6,0,8,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step261143 : Forces 13 101 13 [1,2,0,10,11,7,0,6,12,8,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step173096 : Forces 13 101 12 [1,2,0,10,11,7,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step261140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261142⟩, True.intro⟩, step261143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173097 : Forces 13 101 12 [1,2,0,10,0,7,11,6,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step173098 : Forces 13 101 12 [1,2,0,10,0,7,0,6,11,8,5,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step106793 : Forces 13 101 11 [1,2,0,10,0,7,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step173094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173095⟩, True.intro⟩, step173096⟩, True.intro⟩, step173097⟩, True.intro⟩, step173098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106794 : Forces 13 101 11 [1,2,0,0,10,7,0,6,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step106795 : Forces 13 101 11 [1,2,0,0,0,7,10,6,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step106796 : Forces 13 101 11 [1,2,0,0,0,7,0,6,10,8,5,4] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step55049 : Forces 13 101 10 [1,2,0,0,0,7,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step106791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106792⟩, step106793⟩, step106794⟩, True.intro⟩, step106795⟩, True.intro⟩, step106796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24649 : Forces 13 101 9 [1,2,0,0,0,7,0,6,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step55049
  decide +kernel

theorem step11073 : Forces 13 101 8 [1,2,0,0,0,7,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step24643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24644⟩, step24645⟩, step24646⟩, True.intro⟩, step24647⟩, True.intro⟩, step24648⟩, step24649⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
