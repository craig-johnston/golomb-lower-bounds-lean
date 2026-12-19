import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step131758 : Forces 13 101 11 [1,3,0,9,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207233 : Forces 13 101 12 [1,3,10,9,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step207234 : Forces 13 101 12 [1,3,10,9,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x65325282239cc),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step207235 : Forces 13 101 12 [1,3,10,9,0,6,11,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step207236 : Forces 13 101 12 [1,3,10,9,0,6,0,8,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step207237 : Forces 13 101 12 [1,3,10,9,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step131759 : Forces 13 101 11 [1,3,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207234⟩, True.intro⟩, step207235⟩, True.intro⟩, step207236⟩, step207237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207238 : Forces 13 101 12 [1,3,0,9,10,6,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step298942 : Forces 13 101 13 [1,3,11,9,10,6,0,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step298943 : Forces 13 101 13 [1,3,11,9,10,6,12,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step298944 : Forces 13 101 13 [1,3,11,9,10,6,0,8,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step298945 : Forces 13 101 13 [1,3,11,9,10,6,0,8,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207239 : Forces 13 101 12 [1,3,11,9,10,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step298942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298943⟩, True.intro⟩, step298944⟩, step298945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207240 : Forces 13 101 12 [1,3,0,9,10,6,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step207241 : Forces 13 101 12 [1,3,0,9,10,6,0,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step207242 : Forces 13 101 12 [1,3,0,9,10,6,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131760 : Forces 13 101 11 [1,3,0,9,10,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207240⟩, True.intro⟩, step207241⟩, step207242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207243 : Forces 13 101 12 [1,3,0,9,0,6,10,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step207244 : Forces 13 101 12 [1,3,11,9,0,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step298946 : Forces 13 101 13 [1,3,0,9,11,6,10,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298947 : Forces 13 101 13 [1,3,12,9,11,6,10,8,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step298948 : Forces 13 101 13 [1,3,0,9,11,6,10,8,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step298949 : Forces 13 101 13 [1,3,0,9,11,6,10,8,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step207245 : Forces 13 101 12 [1,3,0,9,11,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step298946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298948⟩, step298949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298950 : Forces 13 101 13 [1,3,0,9,0,6,10,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step298951 : Forces 13 101 13 [1,3,12,9,0,6,10,8,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step298952 : Forces 13 101 13 [1,3,0,9,12,6,10,8,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step298953 : Forces 13 101 13 [1,3,0,9,0,6,10,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207246 : Forces 13 101 12 [1,3,0,9,0,6,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step298950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298951⟩, True.intro⟩, step298952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207247 : Forces 13 101 12 [1,3,0,9,0,6,10,8,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131761 : Forces 13 101 11 [1,3,0,9,0,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207244⟩, True.intro⟩, step207245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207246⟩, step207247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207248 : Forces 13 101 12 [1,3,0,9,0,6,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step298954 : Forces 13 101 13 [1,3,11,9,0,6,0,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step298955 : Forces 13 101 13 [1,3,11,9,12,6,0,8,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step298956 : Forces 13 101 13 [1,3,11,9,0,6,12,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step298957 : Forces 13 101 13 [1,3,11,9,0,6,0,8,10,12,5,2] [] Required := by
  refine priced 3 [(1,p 0x111ce61a2948)] ?_
  decide +kernel

theorem step207249 : Forces 13 101 12 [1,3,11,9,0,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step298954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298955⟩, True.intro⟩, step298956⟩, True.intro⟩, True.intro⟩, step298957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298958 : Forces 13 101 13 [1,3,0,9,11,6,0,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step374993 : Forces 13 101 14 [1,3,12,9,11,6,0,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step374994 : Forces 13 101 14 [1,3,12,9,11,6,13,8,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step374995 : Forces 13 101 14 [1,3,12,9,11,6,0,8,10,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step298959 : Forces 13 101 13 [1,3,12,9,11,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step374993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374994⟩, True.intro⟩, True.intro⟩, step374995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298960 : Forces 13 101 13 [1,3,0,9,11,6,12,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step298961 : Forces 13 101 13 [1,3,0,9,11,6,0,8,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step207250 : Forces 13 101 12 [1,3,0,9,11,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step298958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298960⟩, True.intro⟩, True.intro⟩, step298961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298962 : Forces 13 101 13 [1,3,0,9,0,6,11,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step298963 : Forces 13 101 13 [1,3,12,9,0,6,11,8,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step298964 : Forces 13 101 13 [1,3,0,9,12,6,11,8,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step298965 : Forces 13 101 13 [1,3,0,9,0,6,11,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step207251 : Forces 13 101 12 [1,3,0,9,0,6,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step298962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298963⟩, True.intro⟩, step298964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207252 : Forces 13 101 12 [1,3,0,9,0,6,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131762 : Forces 13 101 11 [1,3,0,9,0,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step207248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207249⟩, True.intro⟩, step207250⟩, True.intro⟩, step207251⟩, True.intro⟩, True.intro⟩, step207252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207253 : Forces 13 101 12 [1,3,0,9,0,6,0,8,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207254 : Forces 13 101 12 [1,3,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step207255 : Forces 13 101 12 [1,3,0,9,11,6,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step207256 : Forces 13 101 12 [1,3,0,9,0,6,11,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step298966 : Forces 13 101 13 [1,3,0,9,0,6,0,8,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step298967 : Forces 13 101 13 [1,3,12,9,0,6,0,8,11,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step298968 : Forces 13 101 13 [1,3,0,9,12,6,0,8,11,10,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step298969 : Forces 13 101 13 [1,3,0,9,0,6,12,8,11,10,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step207257 : Forces 13 101 12 [1,3,0,9,0,6,0,8,11,10,5,2] [] Required := by
  refine splitGap ?_ step298966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298967⟩, True.intro⟩, step298968⟩, True.intro⟩, step298969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131763 : Forces 13 101 11 [1,3,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step207253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207254⟩, True.intro⟩, step207255⟩, True.intro⟩, step207256⟩, True.intro⟩, step207257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72567 : Forces 13 101 10 [1,3,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step131758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131759⟩, True.intro⟩, step131760⟩, True.intro⟩, step131761⟩, True.intro⟩, step131762⟩, step131763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131764 : Forces 13 101 11 [1,3,0,0,9,6,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step207258 : Forces 13 101 12 [1,3,10,0,9,6,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step298970 : Forces 13 101 13 [1,3,10,11,9,6,0,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step298971 : Forces 13 101 13 [1,3,10,11,9,6,12,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step298972 : Forces 13 101 13 [1,3,10,11,9,6,0,8,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step298973 : Forces 13 101 13 [1,3,10,11,9,6,0,8,0,12,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x1325282239cc),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step207259 : Forces 13 101 12 [1,3,10,11,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step298970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298971⟩, True.intro⟩, step298972⟩, step298973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207260 : Forces 13 101 12 [1,3,10,0,9,6,11,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step298974 : Forces 13 101 13 [1,3,10,0,9,6,0,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446232 : Forces 13 101 17 [1,3,10,12,9,6,0,8,11,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446233 : Forces 13 101 17 [1,3,10,12,9,6,16,8,11,0,5,2] [] Required := by
  refine collision 0 5 6 9 35 ?_
  decide +kernel

theorem step446234 : Forces 13 101 17 [1,3,10,12,9,6,0,8,11,16,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step437700 : Forces 13 101 16 [1,3,10,12,9,6,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step446232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446233⟩, True.intro⟩, True.intro⟩, step446234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416955 : Forces 13 101 15 [1,3,10,12,9,6,0,8,11,0,5,2] [] Required := by
  refine advance 4 6 ?_ step437700
  decide +kernel

theorem step374996 : Forces 13 101 14 [1,3,10,12,9,6,0,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416955
  decide +kernel

theorem step298975 : Forces 13 101 13 [1,3,10,12,9,6,0,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step374996
  decide +kernel

theorem step446235 : Forces 13 101 17 [1,3,10,0,9,6,12,8,11,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446236 : Forces 13 101 17 [1,3,10,16,9,6,12,8,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step446237 : Forces 13 101 17 [1,3,10,0,9,6,12,8,11,16,5,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step437701 : Forces 13 101 16 [1,3,10,0,9,6,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step446235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416956 : Forces 13 101 15 [1,3,10,0,9,6,12,8,11,0,5,2] [] Required := by
  refine advance 4 6 ?_ step437701
  decide +kernel

theorem step374997 : Forces 13 101 14 [1,3,10,0,9,6,12,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416956
  decide +kernel

theorem step298976 : Forces 13 101 13 [1,3,10,0,9,6,12,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step374997
  decide +kernel

theorem step298977 : Forces 13 101 13 [1,3,10,0,9,6,0,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207261 : Forces 13 101 12 [1,3,10,0,9,6,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step298974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298975⟩, True.intro⟩, True.intro⟩, step298976⟩, True.intro⟩, True.intro⟩, step298977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207262 : Forces 13 101 12 [1,3,10,0,9,6,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step131765 : Forces 13 101 11 [1,3,10,0,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step207259⟩, True.intro⟩, True.intro⟩, step207260⟩, True.intro⟩, step207261⟩, step207262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207263 : Forces 13 101 12 [1,3,0,10,9,6,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step207264 : Forces 13 101 12 [1,3,11,10,9,6,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step207265 : Forces 13 101 12 [1,3,0,10,9,6,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step207266 : Forces 13 101 12 [1,3,0,10,9,6,0,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step298978 : Forces 13 101 13 [1,3,0,10,9,6,0,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step298979 : Forces 13 101 13 [1,3,12,10,9,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298980 : Forces 13 101 13 [1,3,0,10,9,6,12,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step374998 : Forces 13 101 14 [1,3,0,10,9,6,0,8,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374999 : Forces 13 101 14 [1,3,13,10,9,6,0,8,12,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375000 : Forces 13 101 14 [1,3,0,10,9,6,13,8,12,11,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step298981 : Forces 13 101 13 [1,3,0,10,9,6,0,8,12,11,5,2] [] Required := by
  refine splitGap ?_ step374998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207267 : Forces 13 101 12 [1,3,0,10,9,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step298978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298980⟩, True.intro⟩, step298981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131766 : Forces 13 101 11 [1,3,0,10,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207265⟩, True.intro⟩, step207266⟩, step207267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207268 : Forces 13 101 12 [1,3,0,0,9,6,10,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step207269 : Forces 13 101 12 [1,3,11,0,9,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step298982 : Forces 13 101 13 [1,3,0,11,9,6,10,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298983 : Forces 13 101 13 [1,3,12,11,9,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step298984 : Forces 13 101 13 [1,3,0,11,9,6,10,8,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step375001 : Forces 13 101 14 [1,3,0,11,9,6,10,8,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375002 : Forces 13 101 14 [1,3,13,11,9,6,10,8,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375003 : Forces 13 101 14 [1,3,0,11,9,6,10,8,13,12,5,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step298985 : Forces 13 101 13 [1,3,0,11,9,6,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step375001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207270 : Forces 13 101 12 [1,3,0,11,9,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step298982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298984⟩, step298985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298986 : Forces 13 101 13 [1,3,0,0,9,6,10,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298987 : Forces 13 101 13 [1,3,12,0,9,6,10,8,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step375004 : Forces 13 101 14 [1,3,0,12,9,6,10,8,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375005 : Forces 13 101 14 [1,3,13,12,9,6,10,8,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step375006 : Forces 13 101 14 [1,3,0,12,9,6,10,8,11,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step298988 : Forces 13 101 13 [1,3,0,12,9,6,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step375004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298989 : Forces 13 101 13 [1,3,0,0,9,6,10,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207271 : Forces 13 101 12 [1,3,0,0,9,6,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step298986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298987⟩, step298988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207272 : Forces 13 101 12 [1,3,0,0,9,6,10,8,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131767 : Forces 13 101 11 [1,3,0,0,9,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207269⟩, step207270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207271⟩, step207272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207273 : Forces 13 101 12 [1,3,0,0,9,6,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step207274 : Forces 13 101 12 [1,3,11,0,9,6,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step298990 : Forces 13 101 13 [1,3,0,11,9,6,0,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298991 : Forces 13 101 13 [1,3,12,11,9,6,0,8,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step298992 : Forces 13 101 13 [1,3,0,11,9,6,12,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step375007 : Forces 13 101 14 [1,3,0,11,9,6,0,8,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step375008 : Forces 13 101 14 [1,3,13,11,9,6,0,8,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375009 : Forces 13 101 14 [1,3,0,11,9,6,13,8,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step298993 : Forces 13 101 13 [1,3,0,11,9,6,0,8,10,12,5,2] [] Required := by
  refine splitGap ?_ step375007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207275 : Forces 13 101 12 [1,3,0,11,9,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step298990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298992⟩, True.intro⟩, True.intro⟩, step298993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298994 : Forces 13 101 13 [1,3,0,0,9,6,11,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298995 : Forces 13 101 13 [1,3,12,0,9,6,11,8,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step375010 : Forces 13 101 14 [1,3,0,12,9,6,11,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375011 : Forces 13 101 14 [1,3,13,12,9,6,11,8,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step375012 : Forces 13 101 14 [1,3,0,12,9,6,11,8,10,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step298996 : Forces 13 101 13 [1,3,0,12,9,6,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step375010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298997 : Forces 13 101 13 [1,3,0,0,9,6,11,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step207276 : Forces 13 101 12 [1,3,0,0,9,6,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step298994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298995⟩, step298996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207277 : Forces 13 101 12 [1,3,0,0,9,6,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131768 : Forces 13 101 11 [1,3,0,0,9,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step207273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207274⟩, step207275⟩, True.intro⟩, True.intro⟩, step207276⟩, True.intro⟩, True.intro⟩, step207277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131769 : Forces 13 101 11 [1,3,0,0,9,6,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step72568 : Forces 13 101 10 [1,3,0,0,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step131764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131765⟩, step131766⟩, True.intro⟩, True.intro⟩, step131767⟩, True.intro⟩, step131768⟩, step131769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131770 : Forces 13 101 11 [1,3,0,0,0,6,9,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step131771 : Forces 13 101 11 [1,3,10,0,0,6,9,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x152529162108)] ?_
  decide +kernel

theorem step207278 : Forces 13 101 12 [1,3,0,10,0,6,9,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step207279 : Forces 13 101 12 [1,3,11,10,0,6,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step207280 : Forces 13 101 12 [1,3,0,10,11,6,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step298998 : Forces 13 101 13 [1,3,0,10,0,6,9,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step298999 : Forces 13 101 13 [1,3,12,10,0,6,9,8,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step299000 : Forces 13 101 13 [1,3,0,10,12,6,9,8,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step299001 : Forces 13 101 13 [1,3,0,10,0,6,9,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207281 : Forces 13 101 12 [1,3,0,10,0,6,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step298998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298999⟩, True.intro⟩, step299000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299002 : Forces 13 101 13 [1,3,0,10,0,6,9,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step299003 : Forces 13 101 13 [1,3,12,10,0,6,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299004 : Forces 13 101 13 [1,3,0,10,12,6,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step299005 : Forces 13 101 13 [1,3,0,10,0,6,9,8,12,11,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step207282 : Forces 13 101 12 [1,3,0,10,0,6,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step299002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299003⟩, True.intro⟩, step299004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131772 : Forces 13 101 11 [1,3,0,10,0,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207279⟩, True.intro⟩, step207280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207281⟩, step207282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207283 : Forces 13 101 12 [1,3,0,0,10,6,9,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step207284 : Forces 13 101 12 [1,3,11,0,10,6,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step299006 : Forces 13 101 13 [1,3,0,11,10,6,9,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step299007 : Forces 13 101 13 [1,3,12,11,10,6,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step375013 : Forces 13 101 14 [1,3,0,11,10,6,9,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375014 : Forces 13 101 14 [1,3,13,11,10,6,9,8,12,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step375015 : Forces 13 101 14 [1,3,0,11,10,6,9,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step299008 : Forces 13 101 13 [1,3,0,11,10,6,9,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step375013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299009 : Forces 13 101 13 [1,3,0,11,10,6,9,8,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207285 : Forces 13 101 12 [1,3,0,11,10,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step299006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299008⟩, step299009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299010 : Forces 13 101 13 [1,3,0,0,10,6,9,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299011 : Forces 13 101 13 [1,3,12,0,10,6,9,8,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step299012 : Forces 13 101 13 [1,3,0,12,10,6,9,8,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step299013 : Forces 13 101 13 [1,3,0,0,10,6,9,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207286 : Forces 13 101 12 [1,3,0,0,10,6,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step299010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299011⟩, step299012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207287 : Forces 13 101 12 [1,3,0,0,10,6,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131773 : Forces 13 101 11 [1,3,0,0,10,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207284⟩, step207285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207286⟩, step207287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207288 : Forces 13 101 12 [1,3,0,0,0,6,9,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step207289 : Forces 13 101 12 [1,3,11,0,0,6,9,8,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step299014 : Forces 13 101 13 [1,3,0,11,0,6,9,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299015 : Forces 13 101 13 [1,3,12,11,0,6,9,8,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step299016 : Forces 13 101 13 [1,3,0,11,12,6,9,8,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step299017 : Forces 13 101 13 [1,3,0,11,0,6,9,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207290 : Forces 13 101 12 [1,3,0,11,0,6,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step299014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299015⟩, True.intro⟩, step299016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207291 : Forces 13 101 12 [1,3,0,0,11,6,9,8,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step207292 : Forces 13 101 12 [1,3,0,0,0,6,9,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131774 : Forces 13 101 11 [1,3,0,0,0,6,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step207288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207289⟩, step207290⟩, step207291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131775 : Forces 13 101 11 [1,3,0,0,0,6,9,8,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step72569 : Forces 13 101 10 [1,3,0,0,0,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step131770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131771⟩, step131772⟩, step131773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131774⟩, step131775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131776 : Forces 13 101 11 [1,3,0,0,0,6,0,8,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step207293 : Forces 13 101 12 [1,3,10,0,0,6,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step299018 : Forces 13 101 13 [1,3,10,11,0,6,0,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step437702 : Forces 13 101 16 [1,3,10,11,12,6,0,8,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437703 : Forces 13 101 16 [1,3,10,11,12,6,15,8,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step437704 : Forces 13 101 16 [1,3,10,11,12,6,0,8,9,15,5,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step416957 : Forces 13 101 15 [1,3,10,11,12,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step437702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437703⟩, True.intro⟩, True.intro⟩, step437704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375016 : Forces 13 101 14 [1,3,10,11,12,6,0,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416957
  decide +kernel

theorem step299019 : Forces 13 101 13 [1,3,10,11,12,6,0,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375016
  decide +kernel

theorem step437705 : Forces 13 101 16 [1,3,10,11,0,6,12,8,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step437706 : Forces 13 101 16 [1,3,10,11,15,6,12,8,9,0,5,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step437707 : Forces 13 101 16 [1,3,10,11,0,6,12,8,9,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step416958 : Forces 13 101 15 [1,3,10,11,0,6,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step437705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375017 : Forces 13 101 14 [1,3,10,11,0,6,12,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416958
  decide +kernel

theorem step299020 : Forces 13 101 13 [1,3,10,11,0,6,12,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375017
  decide +kernel

theorem step299021 : Forces 13 101 13 [1,3,10,11,0,6,0,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207294 : Forces 13 101 12 [1,3,10,11,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step299018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299019⟩, True.intro⟩, step299020⟩, True.intro⟩, True.intro⟩, step299021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207295 : Forces 13 101 12 [1,3,10,0,11,6,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step207296 : Forces 13 101 12 [1,3,10,0,0,6,11,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step207297 : Forces 13 101 12 [1,3,10,0,0,6,0,8,9,11,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step131777 : Forces 13 101 11 [1,3,10,0,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step207293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step207294⟩, step207295⟩, True.intro⟩, step207296⟩, True.intro⟩, True.intro⟩, step207297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207298 : Forces 13 101 12 [1,3,0,10,0,6,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step299022 : Forces 13 101 13 [1,3,11,10,0,6,0,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step375018 : Forces 13 101 14 [1,3,11,10,12,6,0,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375019 : Forces 13 101 14 [1,3,11,10,12,6,13,8,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step375020 : Forces 13 101 14 [1,3,11,10,12,6,0,8,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step299023 : Forces 13 101 13 [1,3,11,10,12,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step375018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375019⟩, True.intro⟩, True.intro⟩, step375020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375021 : Forces 13 101 14 [1,3,11,10,0,6,12,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step375022 : Forces 13 101 14 [1,3,11,10,13,6,12,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step375023 : Forces 13 101 14 [1,3,11,10,0,6,12,8,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step299024 : Forces 13 101 13 [1,3,11,10,0,6,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step375021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299025 : Forces 13 101 13 [1,3,11,10,0,6,0,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207299 : Forces 13 101 12 [1,3,11,10,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step299022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299023⟩, True.intro⟩, step299024⟩, True.intro⟩, True.intro⟩, step299025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207300 : Forces 13 101 12 [1,3,0,10,11,6,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step207301 : Forces 13 101 12 [1,3,0,10,0,6,11,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step299026 : Forces 13 101 13 [1,3,0,10,0,6,0,8,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step299027 : Forces 13 101 13 [1,3,12,10,0,6,0,8,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299028 : Forces 13 101 13 [1,3,0,10,12,6,0,8,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step299029 : Forces 13 101 13 [1,3,0,10,0,6,12,8,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step207302 : Forces 13 101 12 [1,3,0,10,0,6,0,8,9,11,5,2] [] Required := by
  refine splitGap ?_ step299026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299027⟩, True.intro⟩, step299028⟩, True.intro⟩, step299029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131778 : Forces 13 101 11 [1,3,0,10,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step207298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207299⟩, True.intro⟩, step207300⟩, True.intro⟩, step207301⟩, True.intro⟩, True.intro⟩, step207302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207303 : Forces 13 101 12 [1,3,0,0,10,6,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step299030 : Forces 13 101 13 [1,3,11,0,10,6,0,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step375024 : Forces 13 101 14 [1,3,11,12,10,6,0,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375025 : Forces 13 101 14 [1,3,11,12,10,6,13,8,9,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step375026 : Forces 13 101 14 [1,3,11,12,10,6,0,8,9,13,5,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step299031 : Forces 13 101 13 [1,3,11,12,10,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step375024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375025⟩, True.intro⟩, True.intro⟩, step375026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375027 : Forces 13 101 14 [1,3,11,0,10,6,12,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375028 : Forces 13 101 14 [1,3,11,13,10,6,12,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step375029 : Forces 13 101 14 [1,3,11,0,10,6,12,8,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step299032 : Forces 13 101 13 [1,3,11,0,10,6,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step375027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299033 : Forces 13 101 13 [1,3,11,0,10,6,0,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207304 : Forces 13 101 12 [1,3,11,0,10,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step299030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299031⟩, True.intro⟩, True.intro⟩, step299032⟩, True.intro⟩, True.intro⟩, step299033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299034 : Forces 13 101 13 [1,3,0,11,10,6,0,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step299035 : Forces 13 101 13 [1,3,12,11,10,6,0,8,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step375030 : Forces 13 101 14 [1,3,0,11,10,6,12,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375031 : Forces 13 101 14 [1,3,13,11,10,6,12,8,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375032 : Forces 13 101 14 [1,3,0,11,10,6,12,8,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step299036 : Forces 13 101 13 [1,3,0,11,10,6,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step375030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299037 : Forces 13 101 13 [1,3,0,11,10,6,0,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207305 : Forces 13 101 12 [1,3,0,11,10,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step299034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299036⟩, True.intro⟩, True.intro⟩, step299037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207306 : Forces 13 101 12 [1,3,0,0,10,6,11,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step207307 : Forces 13 101 12 [1,3,0,0,10,6,0,8,9,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131779 : Forces 13 101 11 [1,3,0,0,10,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step207303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207304⟩, step207305⟩, True.intro⟩, True.intro⟩, step207306⟩, True.intro⟩, True.intro⟩, step207307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207308 : Forces 13 101 12 [1,3,0,0,0,6,10,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step299038 : Forces 13 101 13 [1,3,11,0,0,6,10,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step299039 : Forces 13 101 13 [1,3,11,12,0,6,10,8,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step299040 : Forces 13 101 13 [1,3,11,0,12,6,10,8,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step299041 : Forces 13 101 13 [1,3,11,0,0,6,10,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207309 : Forces 13 101 12 [1,3,11,0,0,6,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step299038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299039⟩, step299040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299042 : Forces 13 101 13 [1,3,0,11,0,6,10,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299043 : Forces 13 101 13 [1,3,12,11,0,6,10,8,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step299044 : Forces 13 101 13 [1,3,0,11,12,6,10,8,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step299045 : Forces 13 101 13 [1,3,0,11,0,6,10,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207310 : Forces 13 101 12 [1,3,0,11,0,6,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step299042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299043⟩, True.intro⟩, step299044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207311 : Forces 13 101 12 [1,3,0,0,11,6,10,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step207312 : Forces 13 101 12 [1,3,0,0,0,6,10,8,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131780 : Forces 13 101 11 [1,3,0,0,0,6,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step207308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207309⟩, step207310⟩, step207311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131781 : Forces 13 101 11 [1,3,0,0,0,6,0,8,9,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step72570 : Forces 13 101 10 [1,3,0,0,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step131776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131777⟩, step131778⟩, step131779⟩, True.intro⟩, step131780⟩, True.intro⟩, True.intro⟩, step131781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131782 : Forces 13 101 11 [1,3,0,0,0,6,0,8,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step131783 : Forces 13 101 11 [1,3,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step207313 : Forces 13 101 12 [1,3,0,10,0,6,0,8,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207314 : Forces 13 101 12 [1,3,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step299046 : Forces 13 101 13 [1,3,0,10,11,6,0,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step299047 : Forces 13 101 13 [1,3,12,10,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375033 : Forces 13 101 14 [1,3,0,10,11,6,12,8,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375034 : Forces 13 101 14 [1,3,13,10,11,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375035 : Forces 13 101 14 [1,3,0,10,11,6,12,8,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step299048 : Forces 13 101 13 [1,3,0,10,11,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step375033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299049 : Forces 13 101 13 [1,3,0,10,11,6,0,8,12,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step207315 : Forces 13 101 12 [1,3,0,10,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step299046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299048⟩, True.intro⟩, step299049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299050 : Forces 13 101 13 [1,3,0,10,0,6,11,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step299051 : Forces 13 101 13 [1,3,12,10,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375036 : Forces 13 101 14 [1,3,0,10,12,6,11,8,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375037 : Forces 13 101 14 [1,3,13,10,12,6,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375038 : Forces 13 101 14 [1,3,0,10,12,6,11,8,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step299052 : Forces 13 101 13 [1,3,0,10,12,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step375036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375039 : Forces 13 101 14 [1,3,0,10,0,6,11,8,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step375040 : Forces 13 101 14 [1,3,13,10,0,6,11,8,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375041 : Forces 13 101 14 [1,3,0,10,13,6,11,8,12,9,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step299053 : Forces 13 101 13 [1,3,0,10,0,6,11,8,12,9,5,2] [] Required := by
  refine splitGap ?_ step375039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375040⟩, True.intro⟩, step375041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207316 : Forces 13 101 12 [1,3,0,10,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step299050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299051⟩, True.intro⟩, step299052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299054 : Forces 13 101 13 [1,3,0,10,0,6,0,8,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step299055 : Forces 13 101 13 [1,3,12,10,0,6,0,8,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step299056 : Forces 13 101 13 [1,3,0,10,12,6,0,8,11,9,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step299057 : Forces 13 101 13 [1,3,0,10,0,6,12,8,11,9,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step207317 : Forces 13 101 12 [1,3,0,10,0,6,0,8,11,9,5,2] [] Required := by
  refine splitGap ?_ step299054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299055⟩, True.intro⟩, step299056⟩, True.intro⟩, step299057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131784 : Forces 13 101 11 [1,3,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step207313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207314⟩, True.intro⟩, step207315⟩, True.intro⟩, step207316⟩, True.intro⟩, step207317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131785 : Forces 13 101 11 [1,3,0,0,10,6,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step131786 : Forces 13 101 11 [1,3,0,0,0,6,10,8,0,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step207318 : Forces 13 101 12 [1,3,0,0,0,6,0,8,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step207319 : Forces 13 101 12 [1,3,11,0,0,6,0,8,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step299058 : Forces 13 101 13 [1,3,0,11,0,6,0,8,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step299059 : Forces 13 101 13 [1,3,12,11,0,6,0,8,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step299060 : Forces 13 101 13 [1,3,0,11,12,6,0,8,10,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step299061 : Forces 13 101 13 [1,3,0,11,0,6,12,8,10,9,5,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step207320 : Forces 13 101 12 [1,3,0,11,0,6,0,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step299058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299059⟩, True.intro⟩, step299060⟩, True.intro⟩, step299061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299062 : Forces 13 101 13 [1,3,0,0,11,6,0,8,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step299063 : Forces 13 101 13 [1,3,12,0,11,6,0,8,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375042 : Forces 13 101 14 [1,3,0,12,11,6,0,8,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step375043 : Forces 13 101 14 [1,3,13,12,11,6,0,8,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375044 : Forces 13 101 14 [1,3,0,12,11,6,13,8,10,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step299064 : Forces 13 101 13 [1,3,0,12,11,6,0,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step375042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299065 : Forces 13 101 13 [1,3,0,0,11,6,12,8,10,9,5,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step207321 : Forces 13 101 12 [1,3,0,0,11,6,0,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step299062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299063⟩, step299064⟩, True.intro⟩, True.intro⟩, step299065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207322 : Forces 13 101 12 [1,3,0,0,0,6,11,8,10,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131787 : Forces 13 101 11 [1,3,0,0,0,6,0,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step207318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207319⟩, step207320⟩, step207321⟩, True.intro⟩, step207322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72571 : Forces 13 101 10 [1,3,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step131782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131783⟩, step131784⟩, step131785⟩, True.intro⟩, step131786⟩, True.intro⟩, step131787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72572 : Forces 13 101 10 [1,3,0,0,0,6,0,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
