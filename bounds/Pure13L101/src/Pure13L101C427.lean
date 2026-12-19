import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step60126 : Forces 13 101 10 [1,4,0,0,0,0,6,2,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step60127 : Forces 13 101 10 [1,4,9,0,0,0,6,2,0,0,7,3] [] Required := by
  refine priced 10000 [(1143,p 0x32992940949c89a58841842082102),(571,p 0x6532528226922106),(857,p 0x194c94a06962108),(1429,p 0x154c94a06962108),(857,p 0x5494a46962108)] ?_
  decide +kernel

theorem step180203 : Forces 13 101 12 [1,4,0,9,0,0,6,2,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step180204 : Forces 13 101 12 [1,4,11,9,0,0,6,2,0,0,7,3] [] Required := by
  refine priced 10002 [(345,p 0x1964c4a05a4e4d118a40a51852882942),(1724,p 0x32992940949c89a2948),(345,p 0x194c94a06962948)] ?_
  decide +kernel

theorem step268137 : Forces 13 101 13 [1,4,0,9,11,0,6,2,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357649 : Forces 13 101 14 [1,4,12,9,11,0,6,2,0,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357650 : Forces 13 101 14 [1,4,12,9,11,13,6,2,0,0,7,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step357651 : Forces 13 101 14 [1,4,12,9,11,0,6,2,13,0,7,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step357652 : Forces 13 101 14 [1,4,12,9,11,0,6,2,0,13,7,3] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step268138 : Forces 13 101 13 [1,4,12,9,11,0,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step357649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357650⟩, True.intro⟩, True.intro⟩, step357651⟩, step357652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268139 : Forces 13 101 13 [1,4,0,9,11,12,6,2,0,0,7,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step268140 : Forces 13 101 13 [1,4,0,9,11,0,6,2,12,0,7,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step357653 : Forces 13 101 14 [1,4,0,9,11,0,6,2,0,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357654 : Forces 13 101 14 [1,4,13,9,11,0,6,2,0,12,7,3] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step357655 : Forces 13 101 14 [1,4,0,9,11,13,6,2,0,12,7,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step357656 : Forces 13 101 14 [1,4,0,9,11,0,6,2,13,12,7,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step268141 : Forces 13 101 13 [1,4,0,9,11,0,6,2,0,12,7,3] [] Required := by
  refine splitGap ?_ step357653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357654⟩, True.intro⟩, True.intro⟩, step357655⟩, True.intro⟩, True.intro⟩, step357656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180205 : Forces 13 101 12 [1,4,0,9,11,0,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step268137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268138⟩, True.intro⟩, True.intro⟩, step268139⟩, True.intro⟩, True.intro⟩, step268140⟩, step268141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268142 : Forces 13 101 13 [1,4,0,9,0,11,6,2,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step268143 : Forces 13 101 13 [1,4,12,9,0,11,6,2,0,0,7,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step357657 : Forces 13 101 14 [1,4,0,9,12,11,6,2,0,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357658 : Forces 13 101 14 [1,4,13,9,12,11,6,2,0,0,7,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step357659 : Forces 13 101 14 [1,4,0,9,12,11,6,2,13,0,7,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step357660 : Forces 13 101 14 [1,4,0,9,12,11,6,2,0,13,7,3] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step268144 : Forces 13 101 13 [1,4,0,9,12,11,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step357657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357659⟩, step357660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268145 : Forces 13 101 13 [1,4,0,9,0,11,6,2,12,0,7,3] [] Required := by
  refine priced 10004 [(465,p 0xc98a48c520628e294626414834618828c2),(233,p 0xc98a48c520628e29462241482c518828c2),(930,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step268146 : Forces 13 101 13 [1,4,0,9,0,11,6,2,0,12,7,3] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step180206 : Forces 13 101 12 [1,4,0,9,0,11,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step268142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268143⟩, True.intro⟩, step268144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268145⟩, step268146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180207 : Forces 13 101 12 [1,4,0,9,0,0,6,2,11,0,7,3] [] Required := by
  refine priced 10004 [(328,p 0x19314918a40c51c9a239482c518828c2),(164,p 0x19314918a40b51c9a239482c518828c2),(328,p 0x19314918a40b51c9a231482c418820c2),(164,p 0x64a52489a294824418820c2),(2295,p 0x34529418c6)] ?_
  decide +kernel

theorem step268147 : Forces 13 101 13 [1,4,0,9,0,0,6,2,0,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step268148 : Forces 13 101 13 [1,4,12,9,0,0,6,2,0,11,7,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step268149 : Forces 13 101 13 [1,4,0,9,12,0,6,2,0,11,7,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step268150 : Forces 13 101 13 [1,4,0,9,0,12,6,2,0,11,7,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step268151 : Forces 13 101 13 [1,4,0,9,0,0,6,2,12,11,7,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step180208 : Forces 13 101 12 [1,4,0,9,0,0,6,2,0,11,7,3] [] Required := by
  refine splitGap ?_ step268147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268148⟩, True.intro⟩, step268149⟩, step268150⟩, True.intro⟩, True.intro⟩, step268151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112640 : Forces 13 101 11 [1,4,0,9,0,0,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step180203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180204⟩, True.intro⟩, step180205⟩, step180206⟩, True.intro⟩, True.intro⟩, step180207⟩, step180208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60128 : Forces 13 101 10 [1,4,0,9,0,0,6,2,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step112640
  decide +kernel

theorem step180209 : Forces 13 101 12 [1,4,0,0,9,0,6,2,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268152 : Forces 13 101 13 [1,4,11,0,9,0,6,2,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step357661 : Forces 13 101 14 [1,4,11,12,9,0,6,2,0,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357662 : Forces 13 101 14 [1,4,11,12,9,13,6,2,0,0,7,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step357663 : Forces 13 101 14 [1,4,11,12,9,0,6,2,13,0,7,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step357664 : Forces 13 101 14 [1,4,11,12,9,0,6,2,0,13,7,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step268153 : Forces 13 101 13 [1,4,11,12,9,0,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step357661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357662⟩, True.intro⟩, True.intro⟩, step357663⟩, step357664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268154 : Forces 13 101 13 [1,4,11,0,9,12,6,2,0,0,7,3] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step268155 : Forces 13 101 13 [1,4,11,0,9,0,6,2,12,0,7,3] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step357665 : Forces 13 101 14 [1,4,11,0,9,0,6,2,0,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step357666 : Forces 13 101 14 [1,4,11,13,9,0,6,2,0,12,7,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step357667 : Forces 13 101 14 [1,4,11,0,9,13,6,2,0,12,7,3] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step357668 : Forces 13 101 14 [1,4,11,0,9,0,6,2,13,12,7,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step268156 : Forces 13 101 13 [1,4,11,0,9,0,6,2,0,12,7,3] [] Required := by
  refine splitGap ?_ step357665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357666⟩, True.intro⟩, step357667⟩, True.intro⟩, True.intro⟩, step357668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180210 : Forces 13 101 12 [1,4,11,0,9,0,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step268152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268153⟩, True.intro⟩, step268154⟩, True.intro⟩, True.intro⟩, step268155⟩, step268156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268157 : Forces 13 101 13 [1,4,0,11,9,0,6,2,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357669 : Forces 13 101 14 [1,4,12,11,9,0,6,2,0,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357670 : Forces 13 101 14 [1,4,12,11,9,13,6,2,0,0,7,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step357671 : Forces 13 101 14 [1,4,12,11,9,0,6,2,13,0,7,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c93144188)] ?_
  decide +kernel

theorem step357672 : Forces 13 101 14 [1,4,12,11,9,0,6,2,0,13,7,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step268158 : Forces 13 101 13 [1,4,12,11,9,0,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step357669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357670⟩, True.intro⟩, True.intro⟩, step357671⟩, step357672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268159 : Forces 13 101 13 [1,4,0,11,9,12,6,2,0,0,7,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step268160 : Forces 13 101 13 [1,4,0,11,9,0,6,2,12,0,7,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step357673 : Forces 13 101 14 [1,4,0,11,9,0,6,2,0,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408207 : Forces 13 101 15 [1,4,13,11,9,0,6,2,0,12,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step408208 : Forces 13 101 15 [1,4,13,11,9,14,6,2,0,12,7,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step408209 : Forces 13 101 15 [1,4,13,11,9,0,6,2,14,12,7,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step357674 : Forces 13 101 14 [1,4,13,11,9,0,6,2,0,12,7,3] [] Required := by
  refine splitGap ?_ step408207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408208⟩, True.intro⟩, True.intro⟩, step408209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357675 : Forces 13 101 14 [1,4,0,11,9,13,6,2,0,12,7,3] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step357676 : Forces 13 101 14 [1,4,0,11,9,0,6,2,13,12,7,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step268161 : Forces 13 101 13 [1,4,0,11,9,0,6,2,0,12,7,3] [] Required := by
  refine splitGap ?_ step357673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357674⟩, True.intro⟩, True.intro⟩, step357675⟩, True.intro⟩, True.intro⟩, step357676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180211 : Forces 13 101 12 [1,4,0,11,9,0,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step268157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268158⟩, True.intro⟩, True.intro⟩, step268159⟩, True.intro⟩, True.intro⟩, step268160⟩, step268161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268162 : Forces 13 101 13 [1,4,0,0,9,11,6,2,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step268163 : Forces 13 101 13 [1,4,12,0,9,11,6,2,0,0,7,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step357677 : Forces 13 101 14 [1,4,0,12,9,11,6,2,0,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357678 : Forces 13 101 14 [1,4,13,12,9,11,6,2,0,0,7,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step357679 : Forces 13 101 14 [1,4,0,12,9,11,6,2,13,0,7,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step357680 : Forces 13 101 14 [1,4,0,12,9,11,6,2,0,13,7,3] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step268164 : Forces 13 101 13 [1,4,0,12,9,11,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step357677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357679⟩, step357680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268165 : Forces 13 101 13 [1,4,0,0,9,11,6,2,12,0,7,3] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step268166 : Forces 13 101 13 [1,4,0,0,9,11,6,2,0,12,7,3] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step180212 : Forces 13 101 12 [1,4,0,0,9,11,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step268162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268163⟩, step268164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268165⟩, step268166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180213 : Forces 13 101 12 [1,4,0,0,9,0,6,2,11,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40c51c99262912c518828c2),(769,p 0x294a0e63091c318818c2),(770,p 0x1218c6)] ?_
  decide +kernel

theorem step268167 : Forces 13 101 13 [1,4,0,0,9,0,6,2,0,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step357681 : Forces 13 101 14 [1,4,12,0,9,0,6,2,0,11,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step408210 : Forces 13 101 15 [1,4,12,13,9,0,6,2,0,11,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step408211 : Forces 13 101 15 [1,4,12,13,9,14,6,2,0,11,7,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step408212 : Forces 13 101 15 [1,4,12,13,9,0,6,2,14,11,7,3] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step357682 : Forces 13 101 14 [1,4,12,13,9,0,6,2,0,11,7,3] [] Required := by
  refine splitGap ?_ step408210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408211⟩, True.intro⟩, True.intro⟩, step408212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357683 : Forces 13 101 14 [1,4,12,0,9,13,6,2,0,11,7,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step357684 : Forces 13 101 14 [1,4,12,0,9,0,6,2,13,11,7,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step268168 : Forces 13 101 13 [1,4,12,0,9,0,6,2,0,11,7,3] [] Required := by
  refine splitGap ?_ step357681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357682⟩, True.intro⟩, step357683⟩, True.intro⟩, True.intro⟩, step357684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268169 : Forces 13 101 13 [1,4,0,12,9,0,6,2,0,11,7,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step268170 : Forces 13 101 13 [1,4,0,0,9,12,6,2,0,11,7,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step268171 : Forces 13 101 13 [1,4,0,0,9,0,6,2,12,11,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step180214 : Forces 13 101 12 [1,4,0,0,9,0,6,2,0,11,7,3] [] Required := by
  refine splitGap ?_ step268167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268168⟩, step268169⟩, True.intro⟩, step268170⟩, True.intro⟩, True.intro⟩, step268171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112641 : Forces 13 101 11 [1,4,0,0,9,0,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step180209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180210⟩, step180211⟩, True.intro⟩, step180212⟩, True.intro⟩, True.intro⟩, step180213⟩, step180214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60129 : Forces 13 101 10 [1,4,0,0,9,0,6,2,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step112641
  decide +kernel

theorem step180215 : Forces 13 101 12 [1,4,0,0,0,9,6,2,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step180216 : Forces 13 101 12 [1,4,11,0,0,9,6,2,0,0,7,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step268172 : Forces 13 101 13 [1,4,0,11,0,9,6,2,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step268173 : Forces 13 101 13 [1,4,12,11,0,9,6,2,0,0,7,3] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step357685 : Forces 13 101 14 [1,4,0,11,12,9,6,2,0,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357686 : Forces 13 101 14 [1,4,13,11,12,9,6,2,0,0,7,3] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step357687 : Forces 13 101 14 [1,4,0,11,12,9,6,2,13,0,7,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step357688 : Forces 13 101 14 [1,4,0,11,12,9,6,2,0,13,7,3] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step268174 : Forces 13 101 13 [1,4,0,11,12,9,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step357685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357687⟩, step357688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268175 : Forces 13 101 13 [1,4,0,11,0,9,6,2,12,0,7,3] [] Required := by
  refine priced 10004 [(465,p 0xc98a48c520628e294626414834618828c2),(233,p 0xc98a48c520628e29462241482c518828c2),(930,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step357689 : Forces 13 101 14 [1,4,0,11,0,9,6,2,0,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357690 : Forces 13 101 14 [1,4,13,11,0,9,6,2,0,12,7,3] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step357691 : Forces 13 101 14 [1,4,0,11,13,9,6,2,0,12,7,3] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step357692 : Forces 13 101 14 [1,4,0,11,0,9,6,2,13,12,7,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step268176 : Forces 13 101 13 [1,4,0,11,0,9,6,2,0,12,7,3] [] Required := by
  refine splitGap ?_ step357689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357690⟩, True.intro⟩, step357691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180217 : Forces 13 101 12 [1,4,0,11,0,9,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step268172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268173⟩, True.intro⟩, step268174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268175⟩, step268176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180218 : Forces 13 101 12 [1,4,0,0,11,9,6,2,0,0,7,3] [] Required := by
  refine priced 3 [(1,p 0x653252812938b1c318818c2)] ?_
  decide +kernel

theorem step180219 : Forces 13 101 12 [1,4,0,0,0,9,6,2,11,0,7,3] [] Required := by
  refine priced 10002 [(741,p 0xc98a48c520628e44f2c418820c2),(370,p 0x62942c91c318818c2),(3704,p 0x59218c6)] ?_
  decide +kernel

theorem step180220 : Forces 13 101 12 [1,4,0,0,0,9,6,2,0,11,7,3] [] Required := by
  refine priced 10003 [(278,p 0xc98940c49c524c4d12c518828c2),(833,p 0x4c94a04a4e34b1c318818c2),(833,p 0x264a5034b1c318818c2),(834,p 0x264a503491c318818c2)] ?_
  decide +kernel

theorem step112642 : Forces 13 101 11 [1,4,0,0,0,9,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step180215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180216⟩, step180217⟩, step180218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180219⟩, step180220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60130 : Forces 13 101 10 [1,4,0,0,0,9,6,2,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step112642
  decide +kernel

theorem step60131 : Forces 13 101 10 [1,4,0,0,0,0,6,2,9,0,7,3] [] Required := by
  refine priced 9999 [(714,p 0x326292314818a3954d12c518828c2),(476,p 0x14a5112c91c318818c2),(239,p 0x52942c91c318818c2),(1428,p 0x1218c6)] ?_
  decide +kernel

theorem step180221 : Forces 13 101 12 [1,4,0,0,0,0,6,2,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step180222 : Forces 13 101 12 [1,4,11,0,0,0,6,2,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step268177 : Forces 13 101 13 [1,4,0,11,0,0,6,2,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step268178 : Forces 13 101 13 [1,4,12,11,0,0,6,2,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step357693 : Forces 13 101 14 [1,4,0,11,12,0,6,2,0,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408213 : Forces 13 101 15 [1,4,13,11,12,0,6,2,0,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step433867 : Forces 13 101 16 [1,4,13,11,12,14,6,2,0,9,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step433868 : Forces 13 101 16 [1,4,13,11,12,14,6,2,15,9,7,3] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step408214 : Forces 13 101 15 [1,4,13,11,12,14,6,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step433867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408215 : Forces 13 101 15 [1,4,13,11,12,0,6,2,14,9,7,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step357694 : Forces 13 101 14 [1,4,13,11,12,0,6,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step408213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408214⟩, True.intro⟩, True.intro⟩, step408215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357695 : Forces 13 101 14 [1,4,0,11,12,13,6,2,0,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step357696 : Forces 13 101 14 [1,4,0,11,12,0,6,2,13,9,7,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step268179 : Forces 13 101 13 [1,4,0,11,12,0,6,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step357693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357694⟩, True.intro⟩, True.intro⟩, step357695⟩, True.intro⟩, True.intro⟩, step357696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357697 : Forces 13 101 14 [1,4,0,11,0,12,6,2,0,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357698 : Forces 13 101 14 [1,4,13,11,0,12,6,2,0,9,7,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step408216 : Forces 13 101 15 [1,4,0,11,13,12,6,2,0,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408217 : Forces 13 101 15 [1,4,14,11,13,12,6,2,0,9,7,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step408218 : Forces 13 101 15 [1,4,0,11,13,12,6,2,14,9,7,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step357699 : Forces 13 101 14 [1,4,0,11,13,12,6,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step408216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357700 : Forces 13 101 14 [1,4,0,11,0,12,6,2,13,9,7,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step268180 : Forces 13 101 13 [1,4,0,11,0,12,6,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step357697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357698⟩, True.intro⟩, step357699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268181 : Forces 13 101 13 [1,4,0,11,0,0,6,2,12,9,7,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step180223 : Forces 13 101 12 [1,4,0,11,0,0,6,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step268177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268178⟩, True.intro⟩, step268179⟩, step268180⟩, True.intro⟩, True.intro⟩, step268181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268182 : Forces 13 101 13 [1,4,0,0,11,0,6,2,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268183 : Forces 13 101 13 [1,4,12,0,11,0,6,2,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step357701 : Forces 13 101 14 [1,4,0,12,11,0,6,2,0,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408219 : Forces 13 101 15 [1,4,13,12,11,0,6,2,0,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step408220 : Forces 13 101 15 [1,4,13,12,11,14,6,2,0,9,7,3] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step408221 : Forces 13 101 15 [1,4,13,12,11,0,6,2,14,9,7,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step357702 : Forces 13 101 14 [1,4,13,12,11,0,6,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step408219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408220⟩, True.intro⟩, True.intro⟩, step408221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357703 : Forces 13 101 14 [1,4,0,12,11,13,6,2,0,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step357704 : Forces 13 101 14 [1,4,0,12,11,0,6,2,13,9,7,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step268184 : Forces 13 101 13 [1,4,0,12,11,0,6,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step357701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357702⟩, True.intro⟩, True.intro⟩, step357703⟩, True.intro⟩, True.intro⟩, step357704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357705 : Forces 13 101 14 [1,4,0,0,11,12,6,2,0,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step357706 : Forces 13 101 14 [1,4,13,0,11,12,6,2,0,9,7,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step408222 : Forces 13 101 15 [1,4,0,13,11,12,6,2,0,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408223 : Forces 13 101 15 [1,4,14,13,11,12,6,2,0,9,7,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step408224 : Forces 13 101 15 [1,4,0,13,11,12,6,2,14,9,7,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step357707 : Forces 13 101 14 [1,4,0,13,11,12,6,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step408222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357708 : Forces 13 101 14 [1,4,0,0,11,12,6,2,13,9,7,3] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step268185 : Forces 13 101 13 [1,4,0,0,11,12,6,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step357705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357706⟩, step357707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268186 : Forces 13 101 13 [1,4,0,0,11,0,6,2,12,9,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step180224 : Forces 13 101 12 [1,4,0,0,11,0,6,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step268182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268183⟩, step268184⟩, True.intro⟩, step268185⟩, True.intro⟩, True.intro⟩, step268186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180225 : Forces 13 101 12 [1,4,0,0,0,11,6,2,0,9,7,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step180226 : Forces 13 101 12 [1,4,0,0,0,0,6,2,11,9,7,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step112643 : Forces 13 101 11 [1,4,0,0,0,0,6,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step180221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180222⟩, step180223⟩, step180224⟩, step180225⟩, True.intro⟩, True.intro⟩, step180226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60132 : Forces 13 101 10 [1,4,0,0,0,0,6,2,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step112643
  decide +kernel

theorem step28023 : Forces 13 101 9 [1,4,0,0,0,0,6,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step60126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60127⟩, step60128⟩, step60129⟩, step60130⟩, True.intro⟩, True.intro⟩, step60131⟩, step60132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12783 : Forces 13 101 8 [1,4,0,0,0,0,6,2,0,0,7,3] [] Required := by
  refine advance 6 8 ?_ step28023
  decide +kernel

theorem step5856 : Forces 13 101 7 [1,4,0,0,0,0,0,2,6,0,0,3] [] Required := by
  refine priced 5002 [(54,p 0x1964c52462906554d134618830c2),(40,p 0x1964c52462905534cf34618830c2),(390,p 0x1964c524629055344d2c518828c2),(121,p 0x62d644d2c91c318818c2)] ?_
  decide +kernel

theorem step12784 : Forces 13 101 8 [1,4,0,0,0,0,0,2,0,6,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step28024 : Forces 13 101 9 [1,4,7,0,0,0,0,2,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step28025 : Forces 13 101 9 [1,4,7,8,0,0,0,2,0,6,0,3] [] Required := by
  refine priced 10001 [(411,p 0x64c5a8c9894154d118a40c51852882942),(222,p 0x64c5a8c9894134d118a40c51852882942),(126,p 0x64c5a8c96941345118a40a51852882942),(159,p 0x64c5a8b94941345114a40a51852882942),(601,p 0x3262d44c94a08a2314a),(32,p 0x3262d44c94a089a294a),(31,p 0x18b5894a489a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step60133 : Forces 13 101 10 [1,4,7,0,8,0,0,2,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step60134 : Forces 13 101 10 [1,4,7,9,8,0,0,2,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step112644 : Forces 13 101 11 [1,4,7,0,8,9,0,2,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112645 : Forces 13 101 11 [1,4,7,10,8,9,0,2,0,6,0,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step112646 : Forces 13 101 11 [1,4,7,0,8,9,10,2,0,6,0,3] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step112647 : Forces 13 101 11 [1,4,7,0,8,9,0,2,10,6,0,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step408225 : Forces 13 101 15 [1,4,7,0,8,9,0,2,0,6,10,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step408226 : Forces 13 101 15 [1,4,7,14,8,9,0,2,0,6,10,3] [] Required := by
  refine priced 10000 [(769,p 0x3262504c839841ca),(1539,p 0x1325282239cc)] ?_
  decide +kernel

theorem step408227 : Forces 13 101 15 [1,4,7,0,8,9,14,2,0,6,10,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step408228 : Forces 13 101 15 [1,4,7,0,8,9,0,2,14,6,10,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step357709 : Forces 13 101 14 [1,4,7,0,8,9,0,2,0,6,10,3] [] Required := by
  refine splitGap ?_ step408225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408226⟩, True.intro⟩, True.intro⟩, step408227⟩, True.intro⟩, step408228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268187 : Forces 13 101 13 [1,4,7,0,8,9,0,2,0,6,10,3] [] Required := by
  refine advance 10 12 ?_ step357709
  decide +kernel

theorem step180227 : Forces 13 101 12 [1,4,7,0,8,9,0,2,0,6,10,3] [] Required := by
  refine advance 0 3 ?_ step268187
  decide +kernel

theorem step112648 : Forces 13 101 11 [1,4,7,0,8,9,0,2,0,6,10,3] [] Required := by
  refine advance 1 3 ?_ step180227
  decide +kernel

theorem step60135 : Forces 13 101 10 [1,4,7,0,8,9,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step112644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112645⟩, True.intro⟩, True.intro⟩, step112646⟩, True.intro⟩, step112647⟩, True.intro⟩, step112648⟩, True.intro⟩
  decide +kernel

theorem step60136 : Forces 13 101 10 [1,4,7,0,8,0,9,2,0,6,0,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step60137 : Forces 13 101 10 [1,4,7,0,8,0,0,2,9,6,0,3] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step60138 : Forces 13 101 10 [1,4,7,0,8,0,0,2,0,6,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step28026 : Forces 13 101 9 [1,4,7,0,8,0,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step60133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60134⟩, True.intro⟩, step60135⟩, step60136⟩, True.intro⟩, step60137⟩, True.intro⟩, step60138⟩, True.intro⟩
  decide +kernel

theorem step60139 : Forces 13 101 10 [1,4,7,0,0,8,0,2,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step60140 : Forces 13 101 10 [1,4,7,9,0,8,0,2,0,6,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step112649 : Forces 13 101 11 [1,4,7,0,9,8,0,2,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112650 : Forces 13 101 11 [1,4,7,10,9,8,0,2,0,6,0,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step112651 : Forces 13 101 11 [1,4,7,0,9,8,10,2,0,6,0,3] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step112652 : Forces 13 101 11 [1,4,7,0,9,8,0,2,10,6,0,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step112653 : Forces 13 101 11 [1,4,7,0,9,8,0,2,0,6,10,3] [] Required := by
  refine priced 10001 [(1667,p 0x2a525044839858841842082102),(1666,p 0x992940839c2108)] ?_
  decide +kernel

theorem step60141 : Forces 13 101 10 [1,4,7,0,9,8,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step112649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112650⟩, True.intro⟩, True.intro⟩, step112651⟩, True.intro⟩, step112652⟩, True.intro⟩, step112653⟩, True.intro⟩
  decide +kernel

theorem step60142 : Forces 13 101 10 [1,4,7,0,0,8,9,2,0,6,0,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step60143 : Forces 13 101 10 [1,4,7,0,0,8,0,2,9,6,0,3] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step60144 : Forces 13 101 10 [1,4,7,0,0,8,0,2,0,6,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step28027 : Forces 13 101 9 [1,4,7,0,0,8,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step60139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60140⟩, step60141⟩, True.intro⟩, step60142⟩, True.intro⟩, step60143⟩, True.intro⟩, step60144⟩, True.intro⟩
  decide +kernel

theorem step28028 : Forces 13 101 9 [1,4,7,0,0,0,8,2,0,6,0,3] [] Required := by
  refine priced 10000 [(769,p 0x64c5a8c96940a49c9a268a41852082902),(154,p 0x64c5a8a94940949c8a258841842082102),(308,p 0x64c5a8a94940949c89a48841842082102),(1077,p 0xc5ac6962108),(615,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step28029 : Forces 13 101 9 [1,4,7,0,0,0,0,2,8,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a278a41852082902),(1,p 0x3262d431692689e68841842082102),(1,p 0x19316a2279a2908)] ?_
  decide +kernel

theorem step28030 : Forces 13 101 9 [1,4,7,0,0,0,0,2,0,6,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step12785 : Forces 13 101 8 [1,4,7,0,0,0,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step28024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28025⟩, step28026⟩, step28027⟩, step28028⟩, True.intro⟩, step28029⟩, True.intro⟩, step28030⟩, True.intro⟩
  decide +kernel

end Pure13L101
