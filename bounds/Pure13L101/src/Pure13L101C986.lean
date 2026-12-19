import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72467 : Forces 13 101 10 [1,3,0,6,0,8,0,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step72468 : Forces 13 101 10 [1,3,9,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step131356 : Forces 13 101 11 [1,3,0,6,9,8,0,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step131357 : Forces 13 101 11 [1,3,10,6,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step206103 : Forces 13 101 12 [1,3,0,6,9,8,10,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step206104 : Forces 13 101 12 [1,3,11,6,9,8,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step297199 : Forces 13 101 13 [1,3,0,6,9,8,10,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297200 : Forces 13 101 13 [1,3,12,6,9,8,10,11,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step297201 : Forces 13 101 13 [1,3,0,6,9,8,10,11,12,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step297202 : Forces 13 101 13 [1,3,0,6,9,8,10,11,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206105 : Forces 13 101 12 [1,3,0,6,9,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step297199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297201⟩, step297202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297203 : Forces 13 101 13 [1,3,0,6,9,8,10,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297204 : Forces 13 101 13 [1,3,12,6,9,8,10,0,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step297205 : Forces 13 101 13 [1,3,0,6,9,8,10,12,11,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step297206 : Forces 13 101 13 [1,3,0,6,9,8,10,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206106 : Forces 13 101 12 [1,3,0,6,9,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step297203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297205⟩, True.intro⟩, step297206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206107 : Forces 13 101 12 [1,3,0,6,9,8,10,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step131358 : Forces 13 101 11 [1,3,0,6,9,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step206103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206105⟩, step206106⟩, step206107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206108 : Forces 13 101 12 [1,3,0,6,9,8,0,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step206109 : Forces 13 101 12 [1,3,11,6,9,8,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step297207 : Forces 13 101 13 [1,3,0,6,9,8,11,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297208 : Forces 13 101 13 [1,3,12,6,9,8,11,10,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step374227 : Forces 13 101 14 [1,3,0,6,9,8,11,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374228 : Forces 13 101 14 [1,3,13,6,9,8,11,10,12,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step416719 : Forces 13 101 15 [1,3,0,6,9,8,11,10,12,13,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step416720 : Forces 13 101 15 [1,3,14,6,9,8,11,10,12,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step374229 : Forces 13 101 14 [1,3,0,6,9,8,11,10,12,13,5,2] [] Required := by
  refine splitGap ?_ step416719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297209 : Forces 13 101 13 [1,3,0,6,9,8,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step374227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297210 : Forces 13 101 13 [1,3,0,6,9,8,11,10,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206110 : Forces 13 101 12 [1,3,0,6,9,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step297207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297209⟩, step297210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297211 : Forces 13 101 13 [1,3,0,6,9,8,0,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297212 : Forces 13 101 13 [1,3,12,6,9,8,0,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step374230 : Forces 13 101 14 [1,3,0,6,9,8,12,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374231 : Forces 13 101 14 [1,3,13,6,9,8,12,10,11,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step374232 : Forces 13 101 14 [1,3,0,6,9,8,12,10,11,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step297213 : Forces 13 101 13 [1,3,0,6,9,8,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step374230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297214 : Forces 13 101 13 [1,3,0,6,9,8,0,10,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206111 : Forces 13 101 12 [1,3,0,6,9,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step297211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297213⟩, True.intro⟩, True.intro⟩, step297214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297215 : Forces 13 101 13 [1,3,0,6,9,8,0,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step297216 : Forces 13 101 13 [1,3,12,6,9,8,0,10,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step374233 : Forces 13 101 14 [1,3,0,6,9,8,12,10,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374234 : Forces 13 101 14 [1,3,13,6,9,8,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374235 : Forces 13 101 14 [1,3,0,6,9,8,12,10,13,11,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step297217 : Forces 13 101 13 [1,3,0,6,9,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step374233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297218 : Forces 13 101 13 [1,3,0,6,9,8,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step206112 : Forces 13 101 12 [1,3,0,6,9,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step297215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297217⟩, True.intro⟩, step297218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131359 : Forces 13 101 11 [1,3,0,6,9,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step206108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206110⟩, True.intro⟩, step206111⟩, step206112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206113 : Forces 13 101 12 [1,3,0,6,9,8,0,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step206114 : Forces 13 101 12 [1,3,11,6,9,8,0,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step297219 : Forces 13 101 13 [1,3,0,6,9,8,11,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297220 : Forces 13 101 13 [1,3,12,6,9,8,11,0,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step297221 : Forces 13 101 13 [1,3,0,6,9,8,11,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step297222 : Forces 13 101 13 [1,3,0,6,9,8,11,0,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206115 : Forces 13 101 12 [1,3,0,6,9,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step297219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297221⟩, True.intro⟩, step297222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297223 : Forces 13 101 13 [1,3,0,6,9,8,0,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297224 : Forces 13 101 13 [1,3,12,6,9,8,0,11,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step297225 : Forces 13 101 13 [1,3,0,6,9,8,12,11,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step297226 : Forces 13 101 13 [1,3,0,6,9,8,0,11,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206116 : Forces 13 101 12 [1,3,0,6,9,8,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step297223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297225⟩, True.intro⟩, True.intro⟩, step297226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297227 : Forces 13 101 13 [1,3,0,6,9,8,0,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step297228 : Forces 13 101 13 [1,3,12,6,9,8,0,0,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step374236 : Forces 13 101 14 [1,3,0,6,9,8,12,0,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step374237 : Forces 13 101 14 [1,3,13,6,9,8,12,0,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374238 : Forces 13 101 14 [1,3,0,6,9,8,12,13,10,11,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step297229 : Forces 13 101 13 [1,3,0,6,9,8,12,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step374236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374239 : Forces 13 101 14 [1,3,0,6,9,8,0,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374240 : Forces 13 101 14 [1,3,13,6,9,8,0,12,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374241 : Forces 13 101 14 [1,3,0,6,9,8,13,12,10,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step297230 : Forces 13 101 13 [1,3,0,6,9,8,0,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step374239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206117 : Forces 13 101 12 [1,3,0,6,9,8,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step297227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297229⟩, step297230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131360 : Forces 13 101 11 [1,3,0,6,9,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step206113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206115⟩, step206116⟩, True.intro⟩, step206117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131361 : Forces 13 101 11 [1,3,0,6,9,8,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72469 : Forces 13 101 10 [1,3,0,6,9,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131358⟩, step131359⟩, step131360⟩, step131361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131362 : Forces 13 101 11 [1,3,0,6,0,8,9,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step131363 : Forces 13 101 11 [1,3,10,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step206118 : Forces 13 101 12 [1,3,0,6,10,8,9,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step206119 : Forces 13 101 12 [1,3,11,6,10,8,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step297231 : Forces 13 101 13 [1,3,0,6,10,8,9,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297232 : Forces 13 101 13 [1,3,12,6,10,8,9,11,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step374242 : Forces 13 101 14 [1,3,0,6,10,8,9,11,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374243 : Forces 13 101 14 [1,3,13,6,10,8,9,11,12,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step374244 : Forces 13 101 14 [1,3,0,6,10,8,9,11,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step297233 : Forces 13 101 13 [1,3,0,6,10,8,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step374242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297234 : Forces 13 101 13 [1,3,0,6,10,8,9,11,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step206120 : Forces 13 101 12 [1,3,0,6,10,8,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step297231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297233⟩, step297234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297235 : Forces 13 101 13 [1,3,0,6,10,8,9,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297236 : Forces 13 101 13 [1,3,12,6,10,8,9,0,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step374245 : Forces 13 101 14 [1,3,0,6,10,8,9,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374246 : Forces 13 101 14 [1,3,13,6,10,8,9,12,11,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step374247 : Forces 13 101 14 [1,3,0,6,10,8,9,12,11,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step297237 : Forces 13 101 13 [1,3,0,6,10,8,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step374245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297238 : Forces 13 101 13 [1,3,0,6,10,8,9,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step206121 : Forces 13 101 12 [1,3,0,6,10,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step297235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297237⟩, True.intro⟩, step297238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206122 : Forces 13 101 12 [1,3,0,6,10,8,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step131364 : Forces 13 101 11 [1,3,0,6,10,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step206118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206120⟩, step206121⟩, step206122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206123 : Forces 13 101 12 [1,3,0,6,0,8,9,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step206124 : Forces 13 101 12 [1,3,11,6,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step206125 : Forces 13 101 12 [1,3,0,6,11,8,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step297239 : Forces 13 101 13 [1,3,0,6,0,8,9,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297240 : Forces 13 101 13 [1,3,12,6,0,8,9,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step374248 : Forces 13 101 14 [1,3,0,6,12,8,9,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374249 : Forces 13 101 14 [1,3,13,6,12,8,9,10,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step374250 : Forces 13 101 14 [1,3,0,6,12,8,9,10,11,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step297241 : Forces 13 101 13 [1,3,0,6,12,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step374248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297242 : Forces 13 101 13 [1,3,0,6,0,8,9,10,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206126 : Forces 13 101 12 [1,3,0,6,0,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step297239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297240⟩, True.intro⟩, step297241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297243 : Forces 13 101 13 [1,3,0,6,0,8,9,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297244 : Forces 13 101 13 [1,3,12,6,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297245 : Forces 13 101 13 [1,3,0,6,12,8,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step374251 : Forces 13 101 14 [1,3,0,6,0,8,9,10,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374252 : Forces 13 101 14 [1,3,13,6,0,8,9,10,12,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374253 : Forces 13 101 14 [1,3,0,6,13,8,9,10,12,11,5,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step297246 : Forces 13 101 13 [1,3,0,6,0,8,9,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step374251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374252⟩, True.intro⟩, step374253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206127 : Forces 13 101 12 [1,3,0,6,0,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step297243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297244⟩, True.intro⟩, step297245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131365 : Forces 13 101 11 [1,3,0,6,0,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step206123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206124⟩, True.intro⟩, step206125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206126⟩, step206127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206128 : Forces 13 101 12 [1,3,0,6,0,8,9,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step206129 : Forces 13 101 12 [1,3,11,6,0,8,9,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step206130 : Forces 13 101 12 [1,3,0,6,11,8,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step297247 : Forces 13 101 13 [1,3,0,6,0,8,9,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297248 : Forces 13 101 13 [1,3,12,6,0,8,9,11,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step297249 : Forces 13 101 13 [1,3,0,6,12,8,9,11,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step297250 : Forces 13 101 13 [1,3,0,6,0,8,9,11,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step206131 : Forces 13 101 12 [1,3,0,6,0,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step297247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297248⟩, True.intro⟩, step297249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297251 : Forces 13 101 13 [1,3,0,6,0,8,9,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step297252 : Forces 13 101 13 [1,3,12,6,0,8,9,0,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297253 : Forces 13 101 13 [1,3,0,6,12,8,9,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step297254 : Forces 13 101 13 [1,3,0,6,0,8,9,12,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206132 : Forces 13 101 12 [1,3,0,6,0,8,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step297251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297252⟩, True.intro⟩, step297253⟩, True.intro⟩, True.intro⟩, step297254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131366 : Forces 13 101 11 [1,3,0,6,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step206128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206129⟩, True.intro⟩, step206130⟩, True.intro⟩, True.intro⟩, step206131⟩, True.intro⟩, step206132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131367 : Forces 13 101 11 [1,3,0,6,0,8,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72470 : Forces 13 101 10 [1,3,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131363⟩, True.intro⟩, step131364⟩, True.intro⟩, True.intro⟩, step131365⟩, step131366⟩, step131367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131368 : Forces 13 101 11 [1,3,0,6,0,8,0,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step131369 : Forces 13 101 11 [1,3,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step206133 : Forces 13 101 12 [1,3,0,6,10,8,0,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step206134 : Forces 13 101 12 [1,3,11,6,10,8,0,9,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step297255 : Forces 13 101 13 [1,3,0,6,10,8,11,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step297256 : Forces 13 101 13 [1,3,12,6,10,8,11,9,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step374254 : Forces 13 101 14 [1,3,0,6,10,8,11,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374255 : Forces 13 101 14 [1,3,13,6,10,8,11,9,12,0,5,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step374256 : Forces 13 101 14 [1,3,0,6,10,8,11,9,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step297257 : Forces 13 101 13 [1,3,0,6,10,8,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step374254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297258 : Forces 13 101 13 [1,3,0,6,10,8,11,9,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206135 : Forces 13 101 12 [1,3,0,6,10,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step297255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297257⟩, step297258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297259 : Forces 13 101 13 [1,3,0,6,10,8,0,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297260 : Forces 13 101 13 [1,3,12,6,10,8,0,9,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step297261 : Forces 13 101 13 [1,3,0,6,10,8,12,9,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step374257 : Forces 13 101 14 [1,3,0,6,10,8,0,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374258 : Forces 13 101 14 [1,3,13,6,10,8,0,9,11,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step374259 : Forces 13 101 14 [1,3,0,6,10,8,13,9,11,12,5,2] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step297262 : Forces 13 101 13 [1,3,0,6,10,8,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step374257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206136 : Forces 13 101 12 [1,3,0,6,10,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step297259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297261⟩, True.intro⟩, True.intro⟩, step297262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206137 : Forces 13 101 12 [1,3,0,6,10,8,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step131370 : Forces 13 101 11 [1,3,0,6,10,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step206133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206135⟩, True.intro⟩, step206136⟩, step206137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206138 : Forces 13 101 12 [1,3,0,6,0,8,10,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step206139 : Forces 13 101 12 [1,3,11,6,0,8,10,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step206140 : Forces 13 101 12 [1,3,0,6,11,8,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step297263 : Forces 13 101 13 [1,3,0,6,0,8,10,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297264 : Forces 13 101 13 [1,3,12,6,0,8,10,9,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step297265 : Forces 13 101 13 [1,3,0,6,12,8,10,9,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step297266 : Forces 13 101 13 [1,3,0,6,0,8,10,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206141 : Forces 13 101 12 [1,3,0,6,0,8,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step297263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297264⟩, True.intro⟩, step297265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206142 : Forces 13 101 12 [1,3,0,6,0,8,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step131371 : Forces 13 101 11 [1,3,0,6,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step206138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206139⟩, True.intro⟩, step206140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206141⟩, step206142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206143 : Forces 13 101 12 [1,3,0,6,0,8,0,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206144 : Forces 13 101 12 [1,3,11,6,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step206145 : Forces 13 101 12 [1,3,0,6,11,8,0,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step206146 : Forces 13 101 12 [1,3,0,6,0,8,11,9,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step297267 : Forces 13 101 13 [1,3,0,6,0,8,0,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297268 : Forces 13 101 13 [1,3,12,6,0,8,0,9,10,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297269 : Forces 13 101 13 [1,3,0,6,12,8,0,9,10,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step297270 : Forces 13 101 13 [1,3,0,6,0,8,12,9,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206147 : Forces 13 101 12 [1,3,0,6,0,8,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step297267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297268⟩, True.intro⟩, step297269⟩, True.intro⟩, step297270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131372 : Forces 13 101 11 [1,3,0,6,0,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step206143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206144⟩, True.intro⟩, step206145⟩, True.intro⟩, step206146⟩, True.intro⟩, True.intro⟩, step206147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206148 : Forces 13 101 12 [1,3,0,6,0,8,0,9,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206149 : Forces 13 101 12 [1,3,11,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step206150 : Forces 13 101 12 [1,3,0,6,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step297271 : Forces 13 101 13 [1,3,0,6,0,8,11,9,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297272 : Forces 13 101 13 [1,3,12,6,0,8,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297273 : Forces 13 101 13 [1,3,0,6,12,8,11,9,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step374260 : Forces 13 101 14 [1,3,0,6,0,8,11,9,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374261 : Forces 13 101 14 [1,3,13,6,0,8,11,9,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374262 : Forces 13 101 14 [1,3,0,6,13,8,11,9,12,10,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step297274 : Forces 13 101 13 [1,3,0,6,0,8,11,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step374260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374261⟩, True.intro⟩, step374262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206151 : Forces 13 101 12 [1,3,0,6,0,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step297271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297272⟩, True.intro⟩, step297273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297275 : Forces 13 101 13 [1,3,0,6,0,8,0,9,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297276 : Forces 13 101 13 [1,3,12,6,0,8,0,9,11,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297277 : Forces 13 101 13 [1,3,0,6,12,8,0,9,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step297278 : Forces 13 101 13 [1,3,0,6,0,8,12,9,11,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206152 : Forces 13 101 12 [1,3,0,6,0,8,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step297275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297276⟩, True.intro⟩, step297277⟩, True.intro⟩, step297278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131373 : Forces 13 101 11 [1,3,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step206148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206149⟩, True.intro⟩, step206150⟩, True.intro⟩, step206151⟩, True.intro⟩, step206152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72471 : Forces 13 101 10 [1,3,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step131368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131369⟩, True.intro⟩, step131370⟩, True.intro⟩, step131371⟩, True.intro⟩, step131372⟩, step131373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131374 : Forces 13 101 11 [1,3,0,6,0,8,0,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step131375 : Forces 13 101 11 [1,3,10,6,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step206153 : Forces 13 101 12 [1,3,0,6,10,8,0,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step206154 : Forces 13 101 12 [1,3,11,6,10,8,0,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step297279 : Forces 13 101 13 [1,3,0,6,10,8,11,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297280 : Forces 13 101 13 [1,3,12,6,10,8,11,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step374263 : Forces 13 101 14 [1,3,0,6,10,8,11,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374264 : Forces 13 101 14 [1,3,13,6,10,8,11,12,9,0,5,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step374265 : Forces 13 101 14 [1,3,0,6,10,8,11,12,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step297281 : Forces 13 101 13 [1,3,0,6,10,8,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step374263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297282 : Forces 13 101 13 [1,3,0,6,10,8,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206155 : Forces 13 101 12 [1,3,0,6,10,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step297279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297281⟩, True.intro⟩, step297282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297283 : Forces 13 101 13 [1,3,0,6,10,8,0,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step297284 : Forces 13 101 13 [1,3,12,6,10,8,0,11,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step297285 : Forces 13 101 13 [1,3,0,6,10,8,12,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step374266 : Forces 13 101 14 [1,3,0,6,10,8,0,11,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374267 : Forces 13 101 14 [1,3,13,6,10,8,0,11,9,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step374268 : Forces 13 101 14 [1,3,0,6,10,8,13,11,9,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step297286 : Forces 13 101 13 [1,3,0,6,10,8,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step374266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206156 : Forces 13 101 12 [1,3,0,6,10,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step297283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297285⟩, True.intro⟩, True.intro⟩, step297286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206157 : Forces 13 101 12 [1,3,0,6,10,8,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step131376 : Forces 13 101 11 [1,3,0,6,10,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step206153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206155⟩, step206156⟩, True.intro⟩, step206157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206158 : Forces 13 101 12 [1,3,0,6,0,8,10,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step297287 : Forces 13 101 13 [1,3,11,6,0,8,10,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step297288 : Forces 13 101 13 [1,3,11,6,12,8,10,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step297289 : Forces 13 101 13 [1,3,11,6,0,8,10,12,9,0,5,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step297290 : Forces 13 101 13 [1,3,11,6,0,8,10,0,9,12,5,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step206159 : Forces 13 101 12 [1,3,11,6,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step297287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297288⟩, True.intro⟩, True.intro⟩, step297289⟩, True.intro⟩, step297290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297291 : Forces 13 101 13 [1,3,0,6,11,8,10,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step297292 : Forces 13 101 13 [1,3,12,6,11,8,10,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step374269 : Forces 13 101 14 [1,3,0,6,11,8,10,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374270 : Forces 13 101 14 [1,3,13,6,11,8,10,12,9,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step374271 : Forces 13 101 14 [1,3,0,6,11,8,10,12,9,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step297293 : Forces 13 101 13 [1,3,0,6,11,8,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step374269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297294 : Forces 13 101 13 [1,3,0,6,11,8,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step206160 : Forces 13 101 12 [1,3,0,6,11,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step297291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297293⟩, True.intro⟩, step297294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297295 : Forces 13 101 13 [1,3,0,6,0,8,10,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step297296 : Forces 13 101 13 [1,3,12,6,0,8,10,11,9,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step297297 : Forces 13 101 13 [1,3,0,6,12,8,10,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step297298 : Forces 13 101 13 [1,3,0,6,0,8,10,11,9,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206161 : Forces 13 101 12 [1,3,0,6,0,8,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step297295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297296⟩, True.intro⟩, step297297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206162 : Forces 13 101 12 [1,3,0,6,0,8,10,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step131377 : Forces 13 101 11 [1,3,0,6,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step206158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206159⟩, True.intro⟩, step206160⟩, True.intro⟩, True.intro⟩, step206161⟩, True.intro⟩, step206162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206163 : Forces 13 101 12 [1,3,0,6,0,8,0,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297299 : Forces 13 101 13 [1,3,11,6,0,8,0,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step297300 : Forces 13 101 13 [1,3,11,6,12,8,0,10,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step297301 : Forces 13 101 13 [1,3,11,6,0,8,12,10,9,0,5,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step297302 : Forces 13 101 13 [1,3,11,6,0,8,0,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206164 : Forces 13 101 12 [1,3,11,6,0,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step297299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297300⟩, True.intro⟩, step297301⟩, True.intro⟩, True.intro⟩, step297302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206165 : Forces 13 101 12 [1,3,0,6,11,8,0,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step206166 : Forces 13 101 12 [1,3,0,6,0,8,11,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step297303 : Forces 13 101 13 [1,3,0,6,0,8,0,10,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297304 : Forces 13 101 13 [1,3,12,6,0,8,0,10,9,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step297305 : Forces 13 101 13 [1,3,0,6,12,8,0,10,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step297306 : Forces 13 101 13 [1,3,0,6,0,8,12,10,9,11,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step206167 : Forces 13 101 12 [1,3,0,6,0,8,0,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step297303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297304⟩, True.intro⟩, step297305⟩, True.intro⟩, step297306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131378 : Forces 13 101 11 [1,3,0,6,0,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step206163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206164⟩, True.intro⟩, step206165⟩, True.intro⟩, step206166⟩, True.intro⟩, True.intro⟩, step206167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206168 : Forces 13 101 12 [1,3,0,6,0,8,0,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206169 : Forces 13 101 12 [1,3,11,6,0,8,0,0,9,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step206170 : Forces 13 101 12 [1,3,0,6,11,8,0,0,9,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step206171 : Forces 13 101 12 [1,3,0,6,0,8,11,0,9,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step297307 : Forces 13 101 13 [1,3,0,6,0,8,0,11,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297308 : Forces 13 101 13 [1,3,12,6,0,8,0,11,9,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step297309 : Forces 13 101 13 [1,3,0,6,12,8,0,11,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step297310 : Forces 13 101 13 [1,3,0,6,0,8,12,11,9,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step206172 : Forces 13 101 12 [1,3,0,6,0,8,0,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step297307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297308⟩, True.intro⟩, step297309⟩, True.intro⟩, step297310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131379 : Forces 13 101 11 [1,3,0,6,0,8,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step206168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206169⟩, True.intro⟩, step206170⟩, True.intro⟩, step206171⟩, step206172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72472 : Forces 13 101 10 [1,3,0,6,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step131374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131375⟩, True.intro⟩, step131376⟩, True.intro⟩, step131377⟩, step131378⟩, True.intro⟩, step131379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131380 : Forces 13 101 11 [1,3,0,6,0,8,0,0,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step131381 : Forces 13 101 11 [1,3,10,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step131382 : Forces 13 101 11 [1,3,0,6,10,8,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step206173 : Forces 13 101 12 [1,3,0,6,0,8,10,0,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step206174 : Forces 13 101 12 [1,3,11,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step297311 : Forces 13 101 13 [1,3,0,6,11,8,10,0,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step297312 : Forces 13 101 13 [1,3,12,6,11,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374272 : Forces 13 101 14 [1,3,0,6,11,8,10,12,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374273 : Forces 13 101 14 [1,3,13,6,11,8,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374274 : Forces 13 101 14 [1,3,0,6,11,8,10,12,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step297313 : Forces 13 101 13 [1,3,0,6,11,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step374272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374275 : Forces 13 101 14 [1,3,0,6,11,8,10,0,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step374276 : Forces 13 101 14 [1,3,13,6,11,8,10,0,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374277 : Forces 13 101 14 [1,3,0,6,11,8,10,13,12,9,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step297314 : Forces 13 101 13 [1,3,0,6,11,8,10,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step374275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206175 : Forces 13 101 12 [1,3,0,6,11,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step297311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297313⟩, step297314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297315 : Forces 13 101 13 [1,3,0,6,0,8,10,11,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297316 : Forces 13 101 13 [1,3,12,6,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step297317 : Forces 13 101 13 [1,3,0,6,12,8,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step297318 : Forces 13 101 13 [1,3,0,6,0,8,10,11,12,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206176 : Forces 13 101 12 [1,3,0,6,0,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step297315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297316⟩, True.intro⟩, step297317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297319 : Forces 13 101 13 [1,3,0,6,0,8,10,0,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step297320 : Forces 13 101 13 [1,3,12,6,0,8,10,0,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step297321 : Forces 13 101 13 [1,3,0,6,12,8,10,0,11,9,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step374278 : Forces 13 101 14 [1,3,0,6,0,8,10,12,11,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374279 : Forces 13 101 14 [1,3,13,6,0,8,10,12,11,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374280 : Forces 13 101 14 [1,3,0,6,13,8,10,12,11,9,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step297322 : Forces 13 101 13 [1,3,0,6,0,8,10,12,11,9,5,2] [] Required := by
  refine splitGap ?_ step374278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374279⟩, True.intro⟩, step374280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206177 : Forces 13 101 12 [1,3,0,6,0,8,10,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step297319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297320⟩, True.intro⟩, step297321⟩, True.intro⟩, True.intro⟩, step297322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131383 : Forces 13 101 11 [1,3,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step206173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206174⟩, True.intro⟩, step206175⟩, True.intro⟩, True.intro⟩, step206176⟩, step206177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206178 : Forces 13 101 12 [1,3,0,6,0,8,0,10,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206179 : Forces 13 101 12 [1,3,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step297323 : Forces 13 101 13 [1,3,0,6,11,8,0,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step297324 : Forces 13 101 13 [1,3,12,6,11,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374281 : Forces 13 101 14 [1,3,0,6,11,8,12,10,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374282 : Forces 13 101 14 [1,3,13,6,11,8,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374283 : Forces 13 101 14 [1,3,0,6,11,8,12,10,13,9,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step297325 : Forces 13 101 13 [1,3,0,6,11,8,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step374281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374284 : Forces 13 101 14 [1,3,0,6,11,8,0,10,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step374285 : Forces 13 101 14 [1,3,13,6,11,8,0,10,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374286 : Forces 13 101 14 [1,3,0,6,11,8,13,10,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step297326 : Forces 13 101 13 [1,3,0,6,11,8,0,10,12,9,5,2] [] Required := by
  refine splitGap ?_ step374284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206180 : Forces 13 101 12 [1,3,0,6,11,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step297323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297325⟩, True.intro⟩, step297326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297327 : Forces 13 101 13 [1,3,0,6,0,8,11,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step297328 : Forces 13 101 13 [1,3,12,6,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374287 : Forces 13 101 14 [1,3,0,6,12,8,11,10,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374288 : Forces 13 101 14 [1,3,13,6,12,8,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374289 : Forces 13 101 14 [1,3,0,6,12,8,11,10,13,9,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step297329 : Forces 13 101 13 [1,3,0,6,12,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step374287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297330 : Forces 13 101 13 [1,3,0,6,0,8,11,10,12,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step206181 : Forces 13 101 12 [1,3,0,6,0,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step297327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297328⟩, True.intro⟩, step297329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297331 : Forces 13 101 13 [1,3,0,6,0,8,0,10,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297332 : Forces 13 101 13 [1,3,12,6,0,8,0,10,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step297333 : Forces 13 101 13 [1,3,0,6,12,8,0,10,11,9,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step297334 : Forces 13 101 13 [1,3,0,6,0,8,12,10,11,9,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step206182 : Forces 13 101 12 [1,3,0,6,0,8,0,10,11,9,5,2] [] Required := by
  refine splitGap ?_ step297331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297332⟩, True.intro⟩, step297333⟩, True.intro⟩, step297334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131384 : Forces 13 101 11 [1,3,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step206178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206179⟩, True.intro⟩, step206180⟩, True.intro⟩, step206181⟩, True.intro⟩, step206182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206183 : Forces 13 101 12 [1,3,0,6,0,8,0,0,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step206184 : Forces 13 101 12 [1,3,11,6,0,8,0,0,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step206185 : Forces 13 101 12 [1,3,0,6,11,8,0,0,10,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step206186 : Forces 13 101 12 [1,3,0,6,0,8,11,0,10,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step297335 : Forces 13 101 13 [1,3,0,6,0,8,0,11,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297336 : Forces 13 101 13 [1,3,12,6,0,8,0,11,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step297337 : Forces 13 101 13 [1,3,0,6,12,8,0,11,10,9,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step374290 : Forces 13 101 14 [1,3,0,6,0,8,12,11,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374291 : Forces 13 101 14 [1,3,13,6,0,8,12,11,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374292 : Forces 13 101 14 [1,3,0,6,13,8,12,11,10,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step297338 : Forces 13 101 13 [1,3,0,6,0,8,12,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step374290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374291⟩, True.intro⟩, step374292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206187 : Forces 13 101 12 [1,3,0,6,0,8,0,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step297335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297336⟩, True.intro⟩, step297337⟩, True.intro⟩, step297338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131385 : Forces 13 101 11 [1,3,0,6,0,8,0,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step206183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206184⟩, True.intro⟩, step206185⟩, True.intro⟩, step206186⟩, step206187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72473 : Forces 13 101 10 [1,3,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step131380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131381⟩, True.intro⟩, step131382⟩, True.intro⟩, step131383⟩, step131384⟩, step131385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33635 : Forces 13 101 9 [1,3,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step72467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72468⟩, True.intro⟩, step72469⟩, True.intro⟩, step72470⟩, step72471⟩, step72472⟩, step72473⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
