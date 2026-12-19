import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23383 : Forces 13 101 9 [1,2,0,0,5,0,0,0,0,7,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step23384 : Forces 13 101 9 [1,2,8,0,5,0,0,0,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step23385 : Forces 13 101 9 [1,2,0,8,5,0,0,0,0,7,6,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step23386 : Forces 13 101 9 [1,2,0,0,5,8,0,0,0,7,6,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step52296 : Forces 13 101 10 [1,2,0,0,5,0,8,0,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step52297 : Forces 13 101 10 [1,2,9,0,5,0,8,0,0,7,6,4] [] Required := by
  refine priced 9999 [(714,p 0xcaa4a0e3c731458a41852082902),(2143,p 0xaa2420e3c63142908),(714,p 0x4c8420318c)] ?_
  decide +kernel

theorem step169214 : Forces 13 101 12 [1,2,0,9,5,0,8,0,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step169215 : Forces 13 101 12 [1,2,11,9,5,0,8,0,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step256738 : Forces 13 101 13 [1,2,0,9,5,11,8,0,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step256739 : Forces 13 101 13 [1,2,12,9,5,11,8,0,0,7,6,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step432483 : Forces 13 101 16 [1,2,0,9,5,11,8,12,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432484 : Forces 13 101 16 [1,2,15,9,5,11,8,12,0,7,6,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450502 : Forces 13 101 19 [1,2,0,9,5,11,8,12,15,7,6,4] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450503 : Forces 13 101 19 [1,2,18,9,5,11,8,12,15,7,6,4] [] Required := by
  refine collision 2 5 8 12 32 ?_
  decide +kernel

theorem step449288 : Forces 13 101 18 [1,2,0,9,5,11,8,12,15,7,6,4] [] Required := by
  refine splitGap ?_ step450502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444597 : Forces 13 101 17 [1,2,0,9,5,11,8,12,15,7,6,4] [] Required := by
  refine advance 9 12 ?_ step449288
  decide +kernel

theorem step432485 : Forces 13 101 16 [1,2,0,9,5,11,8,12,15,7,6,4] [] Required := by
  refine advance 4 6 ?_ step444597
  decide +kernel

theorem step404583 : Forces 13 101 15 [1,2,0,9,5,11,8,12,0,7,6,4] [] Required := by
  refine splitGap ?_ step432483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350412 : Forces 13 101 14 [1,2,0,9,5,11,8,12,0,7,6,4] [] Required := by
  refine advance 3 5 ?_ step404583
  decide +kernel

theorem step256740 : Forces 13 101 13 [1,2,0,9,5,11,8,12,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350412
  decide +kernel

theorem step256741 : Forces 13 101 13 [1,2,0,9,5,11,8,0,12,7,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step169216 : Forces 13 101 12 [1,2,0,9,5,11,8,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step256738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256740⟩, step256741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256742 : Forces 13 101 13 [1,2,0,9,5,0,8,11,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256743 : Forces 13 101 13 [1,2,12,9,5,0,8,11,0,7,6,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step256744 : Forces 13 101 13 [1,2,0,9,5,12,8,11,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step256745 : Forces 13 101 13 [1,2,0,9,5,0,8,11,12,7,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step169217 : Forces 13 101 12 [1,2,0,9,5,0,8,11,0,7,6,4] [] Required := by
  refine splitGap ?_ step256742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256743⟩, True.intro⟩, True.intro⟩, step256744⟩, True.intro⟩, True.intro⟩, step256745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256746 : Forces 13 101 13 [1,2,0,9,5,0,8,0,11,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256747 : Forces 13 101 13 [1,2,12,9,5,0,8,0,11,7,6,4] [] Required := by
  refine collision 1 5 8 12 28 ?_
  decide +kernel

theorem step256748 : Forces 13 101 13 [1,2,0,9,5,12,8,0,11,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step256749 : Forces 13 101 13 [1,2,0,9,5,0,8,12,11,7,6,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step169218 : Forces 13 101 12 [1,2,0,9,5,0,8,0,11,7,6,4] [] Required := by
  refine splitGap ?_ step256746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256747⟩, True.intro⟩, True.intro⟩, step256748⟩, True.intro⟩, step256749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103245 : Forces 13 101 11 [1,2,0,9,5,0,8,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step169214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169215⟩, True.intro⟩, True.intro⟩, step169216⟩, True.intro⟩, step169217⟩, step169218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52298 : Forces 13 101 10 [1,2,0,9,5,0,8,0,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step103245
  decide +kernel

theorem step52299 : Forces 13 101 10 [1,2,0,0,5,9,8,0,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step52300 : Forces 13 101 10 [1,2,0,0,5,0,8,9,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step169219 : Forces 13 101 12 [1,2,0,0,5,0,8,0,9,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step169220 : Forces 13 101 12 [1,2,11,0,5,0,8,0,9,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step169221 : Forces 13 101 12 [1,2,0,11,5,0,8,0,9,7,6,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step169222 : Forces 13 101 12 [1,2,0,0,5,11,8,0,9,7,6,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step169223 : Forces 13 101 12 [1,2,0,0,5,0,8,11,9,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step103246 : Forces 13 101 11 [1,2,0,0,5,0,8,0,9,7,6,4] [] Required := by
  refine splitGap ?_ step169219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169220⟩, step169221⟩, True.intro⟩, step169222⟩, True.intro⟩, step169223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52301 : Forces 13 101 10 [1,2,0,0,5,0,8,0,9,7,6,4] [] Required := by
  refine advance 10 12 ?_ step103246
  decide +kernel

theorem step23387 : Forces 13 101 9 [1,2,0,0,5,0,8,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step52296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52297⟩, step52298⟩, True.intro⟩, step52299⟩, True.intro⟩, step52300⟩, step52301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52302 : Forces 13 101 10 [1,2,0,0,5,0,0,8,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step52303 : Forces 13 101 10 [1,2,9,0,5,0,0,8,0,7,6,4] [] Required := by
  refine priced 9999 [(769,p 0xc96941344831468a41852082902),(769,p 0x99294113463142908),(770,p 0x99294113463142108),(769,p 0x1294913463142108)] ?_
  decide +kernel

theorem step169224 : Forces 13 101 12 [1,2,0,9,5,0,0,8,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step169225 : Forces 13 101 12 [1,2,11,9,5,0,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step256750 : Forces 13 101 13 [1,2,0,9,5,11,0,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256751 : Forces 13 101 13 [1,2,12,9,5,11,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step432486 : Forces 13 101 16 [1,2,0,9,5,11,12,8,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432487 : Forces 13 101 16 [1,2,15,9,5,11,12,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432488 : Forces 13 101 16 [1,2,0,9,5,11,12,8,15,7,6,4] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step404584 : Forces 13 101 15 [1,2,0,9,5,11,12,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step432486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350413 : Forces 13 101 14 [1,2,0,9,5,11,12,8,0,7,6,4] [] Required := by
  refine advance 3 5 ?_ step404584
  decide +kernel

theorem step256752 : Forces 13 101 13 [1,2,0,9,5,11,12,8,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350413
  decide +kernel

theorem step256753 : Forces 13 101 13 [1,2,0,9,5,11,0,8,12,7,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step169226 : Forces 13 101 12 [1,2,0,9,5,11,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step256750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256752⟩, True.intro⟩, step256753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256754 : Forces 13 101 13 [1,2,0,9,5,0,11,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256755 : Forces 13 101 13 [1,2,12,9,5,0,11,8,0,7,6,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step256756 : Forces 13 101 13 [1,2,0,9,5,12,11,8,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step256757 : Forces 13 101 13 [1,2,0,9,5,0,11,8,12,7,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step169227 : Forces 13 101 12 [1,2,0,9,5,0,11,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step256754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256755⟩, True.intro⟩, True.intro⟩, step256756⟩, True.intro⟩, True.intro⟩, step256757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169228 : Forces 13 101 12 [1,2,0,9,5,0,0,8,11,7,6,4] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2)] ?_
  decide +kernel

theorem step103247 : Forces 13 101 11 [1,2,0,9,5,0,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step169224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169225⟩, True.intro⟩, True.intro⟩, step169226⟩, step169227⟩, True.intro⟩, step169228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52304 : Forces 13 101 10 [1,2,0,9,5,0,0,8,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step103247
  decide +kernel

theorem step169229 : Forces 13 101 12 [1,2,0,0,5,9,0,8,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step169230 : Forces 13 101 12 [1,2,11,0,5,9,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step256758 : Forces 13 101 13 [1,2,0,11,5,9,0,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256759 : Forces 13 101 13 [1,2,12,11,5,9,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step432489 : Forces 13 101 16 [1,2,0,11,5,9,12,8,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432490 : Forces 13 101 16 [1,2,15,11,5,9,12,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450504 : Forces 13 101 19 [1,2,0,11,5,9,12,8,15,7,6,4] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450505 : Forces 13 101 19 [1,2,18,11,5,9,12,8,15,7,6,4] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step449289 : Forces 13 101 18 [1,2,0,11,5,9,12,8,15,7,6,4] [] Required := by
  refine splitGap ?_ step450504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444598 : Forces 13 101 17 [1,2,0,11,5,9,12,8,15,7,6,4] [] Required := by
  refine advance 9 12 ?_ step449289
  decide +kernel

theorem step432491 : Forces 13 101 16 [1,2,0,11,5,9,12,8,15,7,6,4] [] Required := by
  refine advance 3 5 ?_ step444598
  decide +kernel

theorem step404585 : Forces 13 101 15 [1,2,0,11,5,9,12,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step432489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350414 : Forces 13 101 14 [1,2,0,11,5,9,12,8,0,7,6,4] [] Required := by
  refine advance 4 6 ?_ step404585
  decide +kernel

theorem step256760 : Forces 13 101 13 [1,2,0,11,5,9,12,8,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350414
  decide +kernel

theorem step256761 : Forces 13 101 13 [1,2,0,11,5,9,0,8,12,7,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step169231 : Forces 13 101 12 [1,2,0,11,5,9,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step256758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256760⟩, True.intro⟩, step256761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256762 : Forces 13 101 13 [1,2,0,0,5,9,11,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step256763 : Forces 13 101 13 [1,2,12,0,5,9,11,8,0,7,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step256764 : Forces 13 101 13 [1,2,0,12,5,9,11,8,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step256765 : Forces 13 101 13 [1,2,0,0,5,9,11,8,12,7,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step169232 : Forces 13 101 12 [1,2,0,0,5,9,11,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step256762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256763⟩, step256764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256766 : Forces 13 101 13 [1,2,0,0,5,9,0,8,11,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step256767 : Forces 13 101 13 [1,2,12,0,5,9,0,8,11,7,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step256768 : Forces 13 101 13 [1,2,0,12,5,9,0,8,11,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step256769 : Forces 13 101 13 [1,2,0,0,5,9,12,8,11,7,6,4] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step169233 : Forces 13 101 12 [1,2,0,0,5,9,0,8,11,7,6,4] [] Required := by
  refine splitGap ?_ step256766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256767⟩, step256768⟩, True.intro⟩, True.intro⟩, step256769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103248 : Forces 13 101 11 [1,2,0,0,5,9,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step169229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169230⟩, step169231⟩, True.intro⟩, True.intro⟩, step169232⟩, True.intro⟩, step169233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52305 : Forces 13 101 10 [1,2,0,0,5,9,0,8,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step103248
  decide +kernel

theorem step52306 : Forces 13 101 10 [1,2,0,0,5,0,9,8,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step52307 : Forces 13 101 10 [1,2,0,0,5,0,0,8,9,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step23388 : Forces 13 101 9 [1,2,0,0,5,0,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step52302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52303⟩, step52304⟩, True.intro⟩, step52305⟩, step52306⟩, True.intro⟩, step52307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52308 : Forces 13 101 10 [1,2,0,0,5,0,0,0,8,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step52309 : Forces 13 101 10 [1,2,9,0,5,0,0,0,8,7,6,4] [] Required := by
  refine priced 9999 [(476,p 0x5513c631468a41852082902),(2381,p 0x4d13c63142908),(476,p 0x4cf3463142908)] ?_
  decide +kernel

theorem step52310 : Forces 13 101 10 [1,2,0,9,5,0,0,0,8,7,6,4] [] Required := by
  refine priced 9 [(1,p 0x5d544731439882c518828c2),(1,p 0x2279a318a)] ?_
  decide +kernel

theorem step52311 : Forces 13 101 10 [1,2,0,0,5,9,0,0,8,7,6,4] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step52312 : Forces 13 101 10 [1,2,0,0,5,0,9,0,8,7,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x4c841c78c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step52313 : Forces 13 101 10 [1,2,0,0,5,0,0,9,8,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step23389 : Forces 13 101 9 [1,2,0,0,5,0,0,0,8,7,6,4] [] Required := by
  refine splitGap ?_ step52308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52309⟩, step52310⟩, True.intro⟩, step52311⟩, step52312⟩, step52313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10772 : Forces 13 101 8 [1,2,0,0,5,0,0,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step23383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23384⟩, step23385⟩, True.intro⟩, step23386⟩, step23387⟩, step23388⟩, step23389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4311 : Forces 13 101 7 [1,2,0,0,0,5,0,0,0,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f2c518828c2),(1,p 0x32cb29a641cc3cd24418820c2),(1,p 0x32ca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step4312 : Forces 13 101 7 [1,2,6,0,0,5,0,0,0,0,0,4] [] Required := by
  refine priced 9999 [(476,p 0x1965965524e62268c41862083102),(714,p 0x196554d120e61a48841842082102),(477,p 0x195d54cf1ce61a2108),(952,p 0x1955344f1ce61a2108)] ?_
  decide +kernel

theorem step10773 : Forces 13 101 8 [1,2,0,6,0,5,0,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step10774 : Forces 13 101 8 [1,2,7,6,0,5,0,0,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step10775 : Forces 13 101 8 [1,2,0,6,7,5,0,0,0,0,0,4] [] Required := by
  refine priced 9997 [(833,p 0xcb2cb2a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step23390 : Forces 13 101 9 [1,2,0,6,0,5,7,0,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step23391 : Forces 13 101 9 [1,2,8,6,0,5,7,0,0,0,0,4] [] Required := by
  refine priced 10 [(1,p 0x196594c941c420c3c52902946),(1,p 0x196554c941c420c3c52902946)] ?_
  decide +kernel

theorem step23392 : Forces 13 101 9 [1,2,0,6,8,5,7,0,0,0,0,4] [] Required := by
  refine priced 10005 [(667,p 0x659659290714830941442083c718838c2),(666,p 0x64a5284210)] ?_
  decide +kernel

theorem step23393 : Forces 13 101 9 [1,2,0,6,0,5,7,8,0,0,0,4] [] Required := by
  refine priced 10002 [(833,p 0x65964a4a04a4e252622394824418820c2),(834,p 0x32caa4a5025271e314824418820c2),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step23394 : Forces 13 101 9 [1,2,0,6,0,5,7,0,8,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52314 : Forces 13 101 10 [1,2,0,6,0,5,7,0,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step52315 : Forces 13 101 10 [1,2,9,6,0,5,7,0,0,8,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step52316 : Forces 13 101 10 [1,2,0,6,9,5,7,0,0,8,0,4] [] Required := by
  refine priced 10002 [(139,p 0x3262d46592d07148309414420834618830c2),(417,p 0x3262d46572907128308414420834618830c2),(555,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step52317 : Forces 13 101 10 [1,2,0,6,0,5,7,9,0,8,0,4] [] Required := by
  refine priced 6 [(1,p 0x19316a2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step52318 : Forces 13 101 10 [1,2,0,6,0,5,7,0,9,8,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step103249 : Forces 13 101 11 [1,2,0,6,0,5,7,0,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step103250 : Forces 13 101 11 [1,2,10,6,0,5,7,0,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103251 : Forces 13 101 11 [1,2,0,6,10,5,7,0,0,8,9,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step103252 : Forces 13 101 11 [1,2,0,6,0,5,7,10,0,8,9,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step103253 : Forces 13 101 11 [1,2,0,6,0,5,7,0,10,8,9,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52319 : Forces 13 101 10 [1,2,0,6,0,5,7,0,0,8,9,4] [] Required := by
  refine splitGap ?_ step103249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103250⟩, True.intro⟩, step103251⟩, True.intro⟩, True.intro⟩, step103252⟩, step103253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23395 : Forces 13 101 9 [1,2,0,6,0,5,7,0,0,8,0,4] [] Required := by
  refine splitGap ?_ step52314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52315⟩, True.intro⟩, step52316⟩, True.intro⟩, True.intro⟩, step52317⟩, step52318⟩, True.intro⟩, step52319⟩, True.intro⟩
  decide +kernel

theorem step23396 : Forces 13 101 9 [1,2,0,6,0,5,7,0,0,0,8,4] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step10776 : Forces 13 101 8 [1,2,0,6,0,5,7,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step23390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23391⟩, True.intro⟩, step23392⟩, True.intro⟩, True.intro⟩, step23393⟩, step23394⟩, step23395⟩, step23396⟩, True.intro⟩
  decide +kernel

theorem step23397 : Forces 13 101 9 [1,2,0,6,0,5,0,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23398 : Forces 13 101 9 [1,2,8,6,0,5,0,7,0,0,0,4] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0a92731118a40c51852882942),(222,p 0x65964c4a0992731118a40c51852882942),(126,p 0x65964b4a0990731118a40a51852882942),(159,p 0x6595ca4a0990731114a40a51852882942),(601,p 0x32ca64a50448398314a),(32,p 0xcb2992940839c294a),(31,p 0x32a92948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step23399 : Forces 13 101 9 [1,2,0,6,8,5,0,7,0,0,0,4] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step52320 : Forces 13 101 10 [1,2,0,6,0,5,8,7,0,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step52321 : Forces 13 101 10 [1,2,9,6,0,5,8,7,0,0,0,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step52322 : Forces 13 101 10 [1,2,0,6,9,5,8,7,0,0,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step52323 : Forces 13 101 10 [1,2,0,6,0,5,8,7,9,0,0,4] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step52324 : Forces 13 101 10 [1,2,0,6,0,5,8,7,0,9,0,4] [] Required := by
  refine priced 10002 [(476,p 0x3262d464b4a0524e25262241482c518828c2),(476,p 0x19316a2e525025271e314824418820c2),(477,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step52325 : Forces 13 101 10 [1,2,0,6,0,5,8,7,0,0,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23400 : Forces 13 101 9 [1,2,0,6,0,5,8,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step52320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52321⟩, True.intro⟩, step52322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52323⟩, step52324⟩, step52325⟩, True.intro⟩
  decide +kernel

theorem step23401 : Forces 13 101 9 [1,2,0,6,0,5,0,7,8,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step52326 : Forces 13 101 10 [1,2,0,6,0,5,0,7,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52327 : Forces 13 101 10 [1,2,9,6,0,5,0,7,0,8,0,4] [] Required := by
  refine priced 9999 [(251,p 0x3262d464c4a0a92731118a40c51862882942),(171,p 0x3262d464c4a0992731118a40c51862882942),(251,p 0x3262d464a4a0990730f14a40a51852882942),(164,p 0x19316a324a504c839878a520528c2944),(178,p 0x64c5a8a92941320e61e2948),(105,p 0x64c5a8a92941120e61a2948),(171,p 0x19316a2a4a50448398314a),(181,p 0x19316a2a4a50447398314a),(101,p 0x19316a264a50447398314a),(4,p 0x64c5a84a52447398314a),(177,p 0x64b5a84a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step52328 : Forces 13 101 10 [1,2,0,6,9,5,0,7,0,8,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step52329 : Forces 13 101 10 [1,2,0,6,0,5,9,7,0,8,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step52330 : Forces 13 101 10 [1,2,0,6,0,5,0,7,9,8,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step103254 : Forces 13 101 11 [1,2,0,6,0,5,0,7,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103255 : Forces 13 101 11 [1,2,10,6,0,5,0,7,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103256 : Forces 13 101 11 [1,2,0,6,10,5,0,7,0,8,9,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step103257 : Forces 13 101 11 [1,2,0,6,0,5,10,7,0,8,9,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step103258 : Forces 13 101 11 [1,2,0,6,0,5,0,7,10,8,9,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52331 : Forces 13 101 10 [1,2,0,6,0,5,0,7,0,8,9,4] [] Required := by
  refine splitGap ?_ step103254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103255⟩, True.intro⟩, step103256⟩, True.intro⟩, step103257⟩, True.intro⟩, step103258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23402 : Forces 13 101 9 [1,2,0,6,0,5,0,7,0,8,0,4] [] Required := by
  refine splitGap ?_ step52326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52327⟩, True.intro⟩, step52328⟩, True.intro⟩, step52329⟩, True.intro⟩, step52330⟩, True.intro⟩, step52331⟩, True.intro⟩
  decide +kernel

theorem step52332 : Forces 13 101 10 [1,2,0,6,0,5,0,7,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52333 : Forces 13 101 10 [1,2,9,6,0,5,0,7,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52334 : Forces 13 101 10 [1,2,0,6,9,5,0,7,0,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step103259 : Forces 13 101 11 [1,2,0,6,0,5,9,7,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step103260 : Forces 13 101 11 [1,2,10,6,0,5,9,7,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103261 : Forces 13 101 11 [1,2,0,6,10,5,9,7,0,0,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step103262 : Forces 13 101 11 [1,2,0,6,0,5,9,7,10,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step169234 : Forces 13 101 12 [1,2,0,6,0,5,9,7,0,10,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step169235 : Forces 13 101 12 [1,2,11,6,0,5,9,7,0,10,8,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step169236 : Forces 13 101 12 [1,2,0,6,11,5,9,7,0,10,8,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step169237 : Forces 13 101 12 [1,2,0,6,0,5,9,7,11,10,8,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step103263 : Forces 13 101 11 [1,2,0,6,0,5,9,7,0,10,8,4] [] Required := by
  refine splitGap ?_ step169234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169235⟩, True.intro⟩, step169236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52335 : Forces 13 101 10 [1,2,0,6,0,5,9,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step103259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103260⟩, True.intro⟩, step103261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103262⟩, step103263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103264 : Forces 13 101 11 [1,2,0,6,0,5,0,7,9,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103265 : Forces 13 101 11 [1,2,10,6,0,5,0,7,9,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103266 : Forces 13 101 11 [1,2,0,6,10,5,0,7,9,0,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step103267 : Forces 13 101 11 [1,2,0,6,0,5,10,7,9,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step103268 : Forces 13 101 11 [1,2,0,6,0,5,0,7,9,10,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52336 : Forces 13 101 10 [1,2,0,6,0,5,0,7,9,0,8,4] [] Required := by
  refine splitGap ?_ step103264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103265⟩, True.intro⟩, step103266⟩, True.intro⟩, step103267⟩, True.intro⟩, True.intro⟩, step103268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103269 : Forces 13 101 11 [1,2,0,6,0,5,0,7,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103270 : Forces 13 101 11 [1,2,10,6,0,5,0,7,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103271 : Forces 13 101 11 [1,2,0,6,10,5,0,7,0,9,8,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step103272 : Forces 13 101 11 [1,2,0,6,0,5,10,7,0,9,8,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step103273 : Forces 13 101 11 [1,2,0,6,0,5,0,7,10,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52337 : Forces 13 101 10 [1,2,0,6,0,5,0,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step103269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103270⟩, True.intro⟩, step103271⟩, True.intro⟩, step103272⟩, True.intro⟩, step103273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23403 : Forces 13 101 9 [1,2,0,6,0,5,0,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step52332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52333⟩, True.intro⟩, step52334⟩, True.intro⟩, step52335⟩, True.intro⟩, step52336⟩, step52337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10777 : Forces 13 101 8 [1,2,0,6,0,5,0,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step23397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23398⟩, True.intro⟩, step23399⟩, True.intro⟩, step23400⟩, True.intro⟩, step23401⟩, step23402⟩, step23403⟩, True.intro⟩
  decide +kernel

theorem step23404 : Forces 13 101 9 [1,2,0,6,0,5,0,0,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23405 : Forces 13 101 9 [1,2,8,6,0,5,0,0,7,0,0,4] [] Required := by
  refine priced 9999 [(251,p 0x659314932a92731118a40c51862882942),(171,p 0x659314932992731118a40c51862882942),(251,p 0x65931492a990730f14a40a51852882942),(164,p 0x32c98a4934c839878a520528c2944),(178,p 0xcb252924d320e61e2948),(105,p 0xcb252924d120e61a2948),(171,p 0x32c94a493448398314a),(181,p 0x32c94a493447398314a),(101,p 0xc98a513447398314a),(4,p 0xc98a511447398314a),(177,p 0xc96a511447398314a),(321,p 0x18b58739c294a)] ?_
  decide +kernel

theorem step23406 : Forces 13 101 9 [1,2,0,6,8,5,0,0,7,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x659314932a92730939441c834618830c2),(222,p 0x65931492a990730739439c82c518828c2),(444,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step23407 : Forces 13 101 9 [1,2,0,6,0,5,8,0,7,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step23408 : Forces 13 101 9 [1,2,0,6,0,5,0,8,7,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step23409 : Forces 13 101 9 [1,2,0,6,0,5,0,0,7,8,0,4] [] Required := by
  refine priced 9999 [(217,p 0x64c5a862d265524e622394834618830c2),(218,p 0x64c5a862d265524e622394834518828c2),(435,p 0x64c5a862d255320e61e394824418820c2),(434,p 0x64c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step52338 : Forces 13 101 10 [1,2,0,6,0,5,0,0,7,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52339 : Forces 13 101 10 [1,2,9,6,0,5,0,0,7,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52340 : Forces 13 101 10 [1,2,0,6,9,5,0,0,7,0,8,4] [] Required := by
  refine priced 10002 [(139,p 0x19314932b94730939441c834618830c2),(417,p 0x19314932a92730839439c834618830c2),(555,p 0x1931492a990730739439c824418820c2),(278,p 0x5294)] ?_
  decide +kernel

theorem step52341 : Forces 13 101 10 [1,2,0,6,0,5,9,0,7,0,8,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step103274 : Forces 13 101 11 [1,2,0,6,0,5,0,9,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103275 : Forces 13 101 11 [1,2,10,6,0,5,0,9,7,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103276 : Forces 13 101 11 [1,2,0,6,10,5,0,9,7,0,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step103277 : Forces 13 101 11 [1,2,0,6,0,5,10,9,7,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step103278 : Forces 13 101 11 [1,2,0,6,0,5,0,9,7,10,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52342 : Forces 13 101 10 [1,2,0,6,0,5,0,9,7,0,8,4] [] Required := by
  refine splitGap ?_ step103274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103275⟩, True.intro⟩, step103276⟩, True.intro⟩, step103277⟩, True.intro⟩, True.intro⟩, step103278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103279 : Forces 13 101 11 [1,2,0,6,0,5,0,0,7,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103280 : Forces 13 101 11 [1,2,10,6,0,5,0,0,7,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103281 : Forces 13 101 11 [1,2,0,6,10,5,0,0,7,9,8,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step103282 : Forces 13 101 11 [1,2,0,6,0,5,10,0,7,9,8,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step103283 : Forces 13 101 11 [1,2,0,6,0,5,0,10,7,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52343 : Forces 13 101 10 [1,2,0,6,0,5,0,0,7,9,8,4] [] Required := by
  refine splitGap ?_ step103279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103280⟩, True.intro⟩, step103281⟩, True.intro⟩, step103282⟩, step103283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23410 : Forces 13 101 9 [1,2,0,6,0,5,0,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step52338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52339⟩, True.intro⟩, step52340⟩, True.intro⟩, step52341⟩, step52342⟩, True.intro⟩, step52343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10778 : Forces 13 101 8 [1,2,0,6,0,5,0,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step23404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23405⟩, True.intro⟩, step23406⟩, True.intro⟩, step23407⟩, step23408⟩, True.intro⟩, step23409⟩, step23410⟩, True.intro⟩
  decide +kernel

end Pure13L101
