import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44689 : Forces 13 101 9 [2,1,0,0,0,5,7,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step44690 : Forces 13 101 9 [2,1,8,0,0,5,7,0,0,0,6,4] [] Required := by
  refine priced 10001 [(588,p 0x32ca64a0e21061e68841842082102),(1177,p 0x32aa64a0e21061e58841842082102),(588,p 0x65321081a2108),(588,p 0x4c8420314a)] ?_
  decide +kernel

theorem step92087 : Forces 13 101 10 [2,1,0,8,0,5,7,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step92088 : Forces 13 101 10 [2,1,9,8,0,5,7,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92089 : Forces 13 101 10 [2,1,0,8,9,5,7,0,0,0,6,4] [] Required := by
  refine priced 33 [(1,p 0x196592d0714830941442083c718838c2),(1,p 0x6594c941c420c24418820c2),(2,p 0x6574c841c420c24418820c2),(5,p 0xaa64210)] ?_
  decide +kernel

theorem step237208 : Forces 13 101 12 [2,1,0,8,0,5,7,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237209 : Forces 13 101 12 [2,1,11,8,0,5,7,9,0,0,6,4] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step237210 : Forces 13 101 12 [2,1,0,8,11,5,7,9,0,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step237211 : Forces 13 101 12 [2,1,0,8,0,5,7,9,11,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(417,p 0x1931491e314824418820c2),(417,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step237212 : Forces 13 101 12 [2,1,0,8,0,5,7,9,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155399 : Forces 13 101 11 [2,1,0,8,0,5,7,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step237208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237209⟩, True.intro⟩, step237210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237211⟩, step237212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92090 : Forces 13 101 10 [2,1,0,8,0,5,7,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155399
  decide +kernel

theorem step92091 : Forces 13 101 10 [2,1,0,8,0,5,7,0,9,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step237213 : Forces 13 101 12 [2,1,0,8,0,5,7,0,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step237214 : Forces 13 101 12 [2,1,11,8,0,5,7,0,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step237215 : Forces 13 101 12 [2,1,0,8,11,5,7,0,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step395794 : Forces 13 101 14 [2,1,0,8,0,5,7,11,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395795 : Forces 13 101 14 [2,1,13,8,0,5,7,11,0,9,6,4] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step395796 : Forces 13 101 14 [2,1,0,8,13,5,7,11,0,9,6,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step428999 : Forces 13 101 15 [2,1,0,8,0,5,7,11,13,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step429000 : Forces 13 101 15 [2,1,14,8,0,5,7,11,13,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429001 : Forces 13 101 15 [2,1,0,8,14,5,7,11,13,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step395797 : Forces 13 101 14 [2,1,0,8,0,5,7,11,13,9,6,4] [] Required := by
  refine splitGap ?_ step428999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429000⟩, True.intro⟩, step429001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332685 : Forces 13 101 13 [2,1,0,8,0,5,7,11,0,9,6,4] [] Required := by
  refine splitGap ?_ step395794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395795⟩, True.intro⟩, step395796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237216 : Forces 13 101 12 [2,1,0,8,0,5,7,11,0,9,6,4] [] Required := by
  refine advance 5 7 ?_ step332685
  decide +kernel

theorem step237217 : Forces 13 101 12 [2,1,0,8,0,5,7,0,11,9,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step155400 : Forces 13 101 11 [2,1,0,8,0,5,7,0,0,9,6,4] [] Required := by
  refine splitGap ?_ step237213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237214⟩, True.intro⟩, step237215⟩, True.intro⟩, True.intro⟩, step237216⟩, step237217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92092 : Forces 13 101 10 [2,1,0,8,0,5,7,0,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155400
  decide +kernel

theorem step44691 : Forces 13 101 9 [2,1,0,8,0,5,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step92087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92088⟩, True.intro⟩, step92089⟩, True.intro⟩, True.intro⟩, step92090⟩, step92091⟩, step92092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92093 : Forces 13 101 10 [2,1,0,0,8,5,7,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step92094 : Forces 13 101 10 [2,1,9,0,8,5,7,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92095 : Forces 13 101 10 [2,1,0,9,8,5,7,0,0,0,6,4] [] Required := by
  refine priced 33 [(1,p 0x196592d0714830941442083c718838c2),(1,p 0x6594c941c420c24418820c2),(2,p 0x6574c841c420c24418820c2),(5,p 0xaa64210)] ?_
  decide +kernel

theorem step92096 : Forces 13 101 10 [2,1,0,0,8,5,7,9,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step237218 : Forces 13 101 12 [2,1,0,0,8,5,7,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237219 : Forces 13 101 12 [2,1,11,0,8,5,7,0,9,0,6,4] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step237220 : Forces 13 101 12 [2,1,0,11,8,5,7,0,9,0,6,4] [] Required := by
  refine priced 10005 [(667,p 0xc98a4992d0714830941442083c718838c2),(2000,p 0x5294)] ?_
  decide +kernel

theorem step237221 : Forces 13 101 12 [2,1,0,0,8,5,7,11,9,0,6,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step237222 : Forces 13 101 12 [2,1,0,0,8,5,7,0,9,11,6,4] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step155401 : Forces 13 101 11 [2,1,0,0,8,5,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step237218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237219⟩, step237220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237221⟩, True.intro⟩, step237222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92097 : Forces 13 101 10 [2,1,0,0,8,5,7,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155401
  decide +kernel

theorem step92098 : Forces 13 101 10 [2,1,0,0,8,5,7,0,0,9,6,4] [] Required := by
  refine priced 10000 [(1667,p 0x5d3210710830d1c318818c2),(1666,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step44692 : Forces 13 101 9 [2,1,0,0,8,5,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step92093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92094⟩, step92095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92096⟩, step92097⟩, step92098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92099 : Forces 13 101 10 [2,1,0,0,0,5,7,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step92100 : Forces 13 101 10 [2,1,9,0,0,5,7,8,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237223 : Forces 13 101 12 [2,1,0,9,0,5,7,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237224 : Forces 13 101 12 [2,1,11,9,0,5,7,8,0,0,6,4] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step237225 : Forces 13 101 12 [2,1,0,9,11,5,7,8,0,0,6,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step237226 : Forces 13 101 12 [2,1,0,9,0,5,7,8,11,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(417,p 0x1931491e314824418820c2),(417,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step395798 : Forces 13 101 14 [2,1,0,9,0,5,7,8,0,11,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395799 : Forces 13 101 14 [2,1,13,9,0,5,7,8,0,11,6,4] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step429002 : Forces 13 101 15 [2,1,0,9,13,5,7,8,0,11,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429003 : Forces 13 101 15 [2,1,14,9,13,5,7,8,0,11,6,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step429004 : Forces 13 101 15 [2,1,0,9,13,5,7,8,14,11,6,4] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step395800 : Forces 13 101 14 [2,1,0,9,13,5,7,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step429002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395801 : Forces 13 101 14 [2,1,0,9,0,5,7,8,13,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step332686 : Forces 13 101 13 [2,1,0,9,0,5,7,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step395798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395799⟩, True.intro⟩, step395800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237227 : Forces 13 101 12 [2,1,0,9,0,5,7,8,0,11,6,4] [] Required := by
  refine advance 5 7 ?_ step332686
  decide +kernel

theorem step155402 : Forces 13 101 11 [2,1,0,9,0,5,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step237223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237224⟩, True.intro⟩, step237225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237226⟩, step237227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92101 : Forces 13 101 10 [2,1,0,9,0,5,7,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155402
  decide +kernel

theorem step92102 : Forces 13 101 10 [2,1,0,0,9,5,7,8,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92103 : Forces 13 101 10 [2,1,0,0,0,5,7,8,9,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step92104 : Forces 13 101 10 [2,1,0,0,0,5,7,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step44693 : Forces 13 101 9 [2,1,0,0,0,5,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step92099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92100⟩, step92101⟩, step92102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92103⟩, step92104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92105 : Forces 13 101 10 [2,1,0,0,0,5,7,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step92106 : Forces 13 101 10 [2,1,9,0,0,5,7,0,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92107 : Forces 13 101 10 [2,1,0,9,0,5,7,0,8,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step237228 : Forces 13 101 12 [2,1,0,0,9,5,7,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237229 : Forces 13 101 12 [2,1,11,0,9,5,7,0,8,0,6,4] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step395802 : Forces 13 101 14 [2,1,0,11,9,5,7,0,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step395803 : Forces 13 101 14 [2,1,13,11,9,5,7,0,8,0,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step395804 : Forces 13 101 14 [2,1,0,11,9,5,7,13,8,0,6,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step395805 : Forces 13 101 14 [2,1,0,11,9,5,7,0,8,13,6,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step332687 : Forces 13 101 13 [2,1,0,11,9,5,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step395802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395804⟩, True.intro⟩, step395805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237230 : Forces 13 101 12 [2,1,0,11,9,5,7,0,8,0,6,4] [] Required := by
  refine advance 5 7 ?_ step332687
  decide +kernel

theorem step237231 : Forces 13 101 12 [2,1,0,0,9,5,7,11,8,0,6,4] [] Required := by
  refine priced 9999 [(476,p 0xc98a48c520628e314614a2933c718838c2),(476,p 0xc94a48b1c318818c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step237232 : Forces 13 101 12 [2,1,0,0,9,5,7,0,8,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step155403 : Forces 13 101 11 [2,1,0,0,9,5,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step237228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237229⟩, step237230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237231⟩, True.intro⟩, step237232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92108 : Forces 13 101 10 [2,1,0,0,9,5,7,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155403
  decide +kernel

theorem step92109 : Forces 13 101 10 [2,1,0,0,0,5,7,9,8,0,6,4] [] Required := by
  refine priced 10002 [(952,p 0x64c524529044f24418820c2),(477,p 0x3262923cd24418820c2),(476,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92110 : Forces 13 101 10 [2,1,0,0,0,5,7,0,8,9,6,4] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step44694 : Forces 13 101 9 [2,1,0,0,0,5,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step92105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92106⟩, step92107⟩, step92108⟩, True.intro⟩, True.intro⟩, step92109⟩, True.intro⟩, step92110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92111 : Forces 13 101 10 [2,1,0,0,0,5,7,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step92112 : Forces 13 101 10 [2,1,9,0,0,5,7,0,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237233 : Forces 13 101 12 [2,1,0,9,0,5,7,0,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step237234 : Forces 13 101 12 [2,1,11,9,0,5,7,0,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step395806 : Forces 13 101 14 [2,1,0,9,11,5,7,0,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step395807 : Forces 13 101 14 [2,1,13,9,11,5,7,0,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395808 : Forces 13 101 14 [2,1,0,9,11,5,7,13,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step395809 : Forces 13 101 14 [2,1,0,9,11,5,7,0,13,8,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x4c841c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step332688 : Forces 13 101 13 [2,1,0,9,11,5,7,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step395806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395808⟩, step395809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237235 : Forces 13 101 12 [2,1,0,9,11,5,7,0,0,8,6,4] [] Required := by
  refine advance 5 7 ?_ step332688
  decide +kernel

theorem step237236 : Forces 13 101 12 [2,1,0,9,0,5,7,11,0,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step237237 : Forces 13 101 12 [2,1,0,9,0,5,7,0,11,8,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step155404 : Forces 13 101 11 [2,1,0,9,0,5,7,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step237233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237234⟩, True.intro⟩, step237235⟩, True.intro⟩, True.intro⟩, step237236⟩, step237237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92113 : Forces 13 101 10 [2,1,0,9,0,5,7,0,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155404
  decide +kernel

theorem step92114 : Forces 13 101 10 [2,1,0,0,9,5,7,0,0,8,6,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step237238 : Forces 13 101 12 [2,1,0,0,0,5,7,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step237239 : Forces 13 101 12 [2,1,11,0,0,5,7,9,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step395810 : Forces 13 101 14 [2,1,0,11,0,5,7,9,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395811 : Forces 13 101 14 [2,1,13,11,0,5,7,9,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395812 : Forces 13 101 14 [2,1,0,11,13,5,7,9,0,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step395813 : Forces 13 101 14 [2,1,0,11,0,5,7,9,13,8,6,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step332689 : Forces 13 101 13 [2,1,0,11,0,5,7,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step395810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395811⟩, True.intro⟩, step395812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237240 : Forces 13 101 12 [2,1,0,11,0,5,7,9,0,8,6,4] [] Required := by
  refine advance 5 7 ?_ step332689
  decide +kernel

theorem step237241 : Forces 13 101 12 [2,1,0,0,11,5,7,9,0,8,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step237242 : Forces 13 101 12 [2,1,0,0,0,5,7,9,11,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step155405 : Forces 13 101 11 [2,1,0,0,0,5,7,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step237238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237239⟩, step237240⟩, step237241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92115 : Forces 13 101 10 [2,1,0,0,0,5,7,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155405
  decide +kernel

theorem step92116 : Forces 13 101 10 [2,1,0,0,0,5,7,0,9,8,6,4] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step44695 : Forces 13 101 9 [2,1,0,0,0,5,7,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step92111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92112⟩, step92113⟩, step92114⟩, True.intro⟩, True.intro⟩, step92115⟩, step92116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19844 : Forces 13 101 8 [2,1,0,0,0,5,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step44689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44690⟩, step44691⟩, step44692⟩, True.intro⟩, True.intro⟩, step44693⟩, step44694⟩, step44695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44696 : Forces 13 101 9 [2,1,0,0,0,5,0,7,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44697 : Forces 13 101 9 [2,1,8,0,0,5,0,7,0,0,6,4] [] Required := by
  refine priced 10001 [(145,p 0x32c98941324e62268c41862083102),(1449,p 0x32a92941120e61a58841842082102),(1015,p 0x2a99294111ce61a2108),(1884,p 0x5494a4294a)] ?_
  decide +kernel

theorem step92117 : Forces 13 101 10 [2,1,0,8,0,5,0,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92118 : Forces 13 101 10 [2,1,9,8,0,5,0,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92119 : Forces 13 101 10 [2,1,0,8,9,5,0,7,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step237243 : Forces 13 101 12 [2,1,0,8,0,5,9,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237244 : Forces 13 101 12 [2,1,11,8,0,5,9,7,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step237245 : Forces 13 101 12 [2,1,0,8,11,5,9,7,0,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step332690 : Forces 13 101 13 [2,1,0,8,0,5,9,7,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332691 : Forces 13 101 13 [2,1,12,8,0,5,9,7,11,0,6,4] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step332692 : Forces 13 101 13 [2,1,0,8,12,5,9,7,11,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332693 : Forces 13 101 13 [2,1,0,8,0,5,9,7,11,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step237246 : Forces 13 101 12 [2,1,0,8,0,5,9,7,11,0,6,4] [] Required := by
  refine splitGap ?_ step332690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332691⟩, True.intro⟩, step332692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237247 : Forces 13 101 12 [2,1,0,8,0,5,9,7,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155406 : Forces 13 101 11 [2,1,0,8,0,5,9,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step237243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237244⟩, True.intro⟩, step237245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237246⟩, step237247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92120 : Forces 13 101 10 [2,1,0,8,0,5,9,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155406
  decide +kernel

theorem step237248 : Forces 13 101 12 [2,1,0,8,0,5,0,7,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237249 : Forces 13 101 12 [2,1,11,8,0,5,0,7,9,0,6,4] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step237250 : Forces 13 101 12 [2,1,0,8,11,5,0,7,9,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step237251 : Forces 13 101 12 [2,1,0,8,0,5,11,7,9,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step237252 : Forces 13 101 12 [2,1,0,8,0,5,0,7,9,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155407 : Forces 13 101 11 [2,1,0,8,0,5,0,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step237248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237249⟩, True.intro⟩, step237250⟩, True.intro⟩, step237251⟩, True.intro⟩, True.intro⟩, step237252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92121 : Forces 13 101 10 [2,1,0,8,0,5,0,7,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155407
  decide +kernel

theorem step237253 : Forces 13 101 12 [2,1,0,8,0,5,0,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237254 : Forces 13 101 12 [2,1,11,8,0,5,0,7,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step237255 : Forces 13 101 12 [2,1,0,8,11,5,0,7,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step332694 : Forces 13 101 13 [2,1,0,8,0,5,11,7,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332695 : Forces 13 101 13 [2,1,12,8,0,5,11,7,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step395814 : Forces 13 101 14 [2,1,0,8,12,5,11,7,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395815 : Forces 13 101 14 [2,1,13,8,12,5,11,7,0,9,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step395816 : Forces 13 101 14 [2,1,0,8,12,5,11,7,13,9,6,4] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step332696 : Forces 13 101 13 [2,1,0,8,12,5,11,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step395814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332697 : Forces 13 101 13 [2,1,0,8,0,5,11,7,12,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step237256 : Forces 13 101 12 [2,1,0,8,0,5,11,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step332694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332695⟩, True.intro⟩, step332696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237257 : Forces 13 101 12 [2,1,0,8,0,5,0,7,11,9,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155408 : Forces 13 101 11 [2,1,0,8,0,5,0,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step237253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237254⟩, True.intro⟩, step237255⟩, True.intro⟩, step237256⟩, True.intro⟩, step237257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92122 : Forces 13 101 10 [2,1,0,8,0,5,0,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155408
  decide +kernel

theorem step44698 : Forces 13 101 9 [2,1,0,8,0,5,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step92117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92118⟩, True.intro⟩, step92119⟩, True.intro⟩, step92120⟩, True.intro⟩, step92121⟩, step92122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92123 : Forces 13 101 10 [2,1,0,0,8,5,0,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92124 : Forces 13 101 10 [2,1,9,0,8,5,0,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92125 : Forces 13 101 10 [2,1,0,9,8,5,0,7,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step92126 : Forces 13 101 10 [2,1,0,0,8,5,9,7,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step237258 : Forces 13 101 12 [2,1,0,0,8,5,0,7,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237259 : Forces 13 101 12 [2,1,11,0,8,5,0,7,9,0,6,4] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520a92730939478c41862083102),(1111,p 0x16a50839c2108),(555,p 0x16a50739c2108),(1111,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step237260 : Forces 13 101 12 [2,1,0,11,8,5,0,7,9,0,6,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step237261 : Forces 13 101 12 [2,1,0,0,8,5,11,7,9,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step332698 : Forces 13 101 13 [2,1,0,0,8,5,0,7,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step332699 : Forces 13 101 13 [2,1,12,0,8,5,0,7,9,11,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step332700 : Forces 13 101 13 [2,1,0,12,8,5,0,7,9,11,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step332701 : Forces 13 101 13 [2,1,0,0,8,5,12,7,9,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step237262 : Forces 13 101 12 [2,1,0,0,8,5,0,7,9,11,6,4] [] Required := by
  refine splitGap ?_ step332698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332699⟩, step332700⟩, True.intro⟩, True.intro⟩, step332701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155409 : Forces 13 101 11 [2,1,0,0,8,5,0,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step237258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237259⟩, step237260⟩, True.intro⟩, True.intro⟩, step237261⟩, True.intro⟩, True.intro⟩, step237262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92127 : Forces 13 101 10 [2,1,0,0,8,5,0,7,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155409
  decide +kernel

theorem step237263 : Forces 13 101 12 [2,1,0,0,8,5,0,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step237264 : Forces 13 101 12 [2,1,11,0,8,5,0,7,0,9,6,4] [] Required := by
  refine priced 2 [(1,p 0x12948739c2908),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step237265 : Forces 13 101 12 [2,1,0,11,8,5,0,7,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step237266 : Forces 13 101 12 [2,1,0,0,8,5,11,7,0,9,6,4] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step332702 : Forces 13 101 13 [2,1,0,0,8,5,0,7,11,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step332703 : Forces 13 101 13 [2,1,12,0,8,5,0,7,11,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step332704 : Forces 13 101 13 [2,1,0,12,8,5,0,7,11,9,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step332705 : Forces 13 101 13 [2,1,0,0,8,5,12,7,11,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step237267 : Forces 13 101 12 [2,1,0,0,8,5,0,7,11,9,6,4] [] Required := by
  refine splitGap ?_ step332702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332703⟩, step332704⟩, True.intro⟩, True.intro⟩, step332705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155410 : Forces 13 101 11 [2,1,0,0,8,5,0,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step237263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237264⟩, step237265⟩, True.intro⟩, True.intro⟩, step237266⟩, True.intro⟩, step237267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92128 : Forces 13 101 10 [2,1,0,0,8,5,0,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155410
  decide +kernel

theorem step44699 : Forces 13 101 9 [2,1,0,0,8,5,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step92123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92124⟩, step92125⟩, True.intro⟩, True.intro⟩, step92126⟩, True.intro⟩, step92127⟩, step92128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92129 : Forces 13 101 10 [2,1,0,0,0,5,8,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step92130 : Forces 13 101 10 [2,1,9,0,0,5,8,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237268 : Forces 13 101 12 [2,1,0,9,0,5,8,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237269 : Forces 13 101 12 [2,1,11,9,0,5,8,7,0,0,6,4] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step237270 : Forces 13 101 12 [2,1,0,9,11,5,8,7,0,0,6,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step237271 : Forces 13 101 12 [2,1,0,9,0,5,8,7,11,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x325a92294822394824418820c2),(834,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step332706 : Forces 13 101 13 [2,1,0,9,0,5,8,7,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332707 : Forces 13 101 13 [2,1,12,9,0,5,8,7,0,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step332708 : Forces 13 101 13 [2,1,0,9,12,5,8,7,0,11,6,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step332709 : Forces 13 101 13 [2,1,0,9,0,5,8,7,12,11,6,4] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step237272 : Forces 13 101 12 [2,1,0,9,0,5,8,7,0,11,6,4] [] Required := by
  refine splitGap ?_ step332706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332707⟩, True.intro⟩, step332708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155411 : Forces 13 101 11 [2,1,0,9,0,5,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step237268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237269⟩, True.intro⟩, step237270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237271⟩, step237272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92131 : Forces 13 101 10 [2,1,0,9,0,5,8,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155411
  decide +kernel

theorem step92132 : Forces 13 101 10 [2,1,0,0,9,5,8,7,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92133 : Forces 13 101 10 [2,1,0,0,0,5,8,7,9,0,6,4] [] Required := by
  refine priced 10002 [(952,p 0x64c524529044f24418820c2),(477,p 0x3262923cd24418820c2),(476,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92134 : Forces 13 101 10 [2,1,0,0,0,5,8,7,0,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step44700 : Forces 13 101 9 [2,1,0,0,0,5,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step92129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92130⟩, step92131⟩, step92132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92133⟩, step92134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92135 : Forces 13 101 10 [2,1,0,0,0,5,0,7,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92136 : Forces 13 101 10 [2,1,9,0,0,5,0,7,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237273 : Forces 13 101 12 [2,1,0,9,0,5,0,7,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237274 : Forces 13 101 12 [2,1,11,9,0,5,0,7,8,0,6,4] [] Required := by
  refine priced 10004 [(455,p 0xc98a48c520a9273111ca40c51862883142),(1363,p 0xc94a49120e61a2948)] ?_
  decide +kernel

theorem step332710 : Forces 13 101 13 [2,1,0,9,11,5,0,7,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step332711 : Forces 13 101 13 [2,1,12,9,11,5,0,7,8,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step332712 : Forces 13 101 13 [2,1,0,9,11,5,12,7,8,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332713 : Forces 13 101 13 [2,1,0,9,11,5,0,7,8,12,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step237275 : Forces 13 101 12 [2,1,0,9,11,5,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step332710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332712⟩, True.intro⟩, True.intro⟩, step332713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237276 : Forces 13 101 12 [2,1,0,9,0,5,11,7,8,0,6,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step237277 : Forces 13 101 12 [2,1,0,9,0,5,0,7,8,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155412 : Forces 13 101 11 [2,1,0,9,0,5,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step237273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237274⟩, True.intro⟩, step237275⟩, True.intro⟩, step237276⟩, True.intro⟩, True.intro⟩, step237277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92137 : Forces 13 101 10 [2,1,0,9,0,5,0,7,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155412
  decide +kernel

theorem step237278 : Forces 13 101 12 [2,1,0,0,9,5,0,7,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237279 : Forces 13 101 12 [2,1,11,0,9,5,0,7,8,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step237280 : Forces 13 101 12 [2,1,0,11,9,5,0,7,8,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step237281 : Forces 13 101 12 [2,1,0,0,9,5,11,7,8,0,6,4] [] Required := by
  refine priced 9999 [(476,p 0x64c52462902d4714a31134618830c2),(476,p 0x19314916a40d24418820c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step332714 : Forces 13 101 13 [2,1,0,0,9,5,0,7,8,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step332715 : Forces 13 101 13 [2,1,12,0,9,5,0,7,8,11,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step332716 : Forces 13 101 13 [2,1,0,12,9,5,0,7,8,11,6,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step332717 : Forces 13 101 13 [2,1,0,0,9,5,12,7,8,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step237282 : Forces 13 101 12 [2,1,0,0,9,5,0,7,8,11,6,4] [] Required := by
  refine splitGap ?_ step332714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332715⟩, step332716⟩, True.intro⟩, True.intro⟩, step332717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155413 : Forces 13 101 11 [2,1,0,0,9,5,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step237278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237279⟩, step237280⟩, True.intro⟩, True.intro⟩, step237281⟩, True.intro⟩, True.intro⟩, step237282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92138 : Forces 13 101 10 [2,1,0,0,9,5,0,7,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155413
  decide +kernel

theorem step92139 : Forces 13 101 10 [2,1,0,0,0,5,9,7,8,0,6,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92140 : Forces 13 101 10 [2,1,0,0,0,5,0,7,8,9,6,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step44701 : Forces 13 101 9 [2,1,0,0,0,5,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step92135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92136⟩, step92137⟩, step92138⟩, True.intro⟩, step92139⟩, True.intro⟩, True.intro⟩, step92140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92141 : Forces 13 101 10 [2,1,0,0,0,5,0,7,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92142 : Forces 13 101 10 [2,1,9,0,0,5,0,7,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237283 : Forces 13 101 12 [2,1,0,9,0,5,0,7,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237284 : Forces 13 101 12 [2,1,11,9,0,5,0,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step332718 : Forces 13 101 13 [2,1,0,9,11,5,0,7,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332719 : Forces 13 101 13 [2,1,12,9,11,5,0,7,0,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step395817 : Forces 13 101 14 [2,1,0,9,11,5,12,7,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395818 : Forces 13 101 14 [2,1,13,9,11,5,12,7,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395819 : Forces 13 101 14 [2,1,0,9,11,5,12,7,13,8,6,4] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step332720 : Forces 13 101 13 [2,1,0,9,11,5,12,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step395817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332721 : Forces 13 101 13 [2,1,0,9,11,5,0,7,12,8,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step237285 : Forces 13 101 12 [2,1,0,9,11,5,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step332718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332720⟩, True.intro⟩, step332721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237286 : Forces 13 101 12 [2,1,0,9,0,5,11,7,0,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step237287 : Forces 13 101 12 [2,1,0,9,0,5,0,7,11,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step155414 : Forces 13 101 11 [2,1,0,9,0,5,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step237283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237284⟩, True.intro⟩, step237285⟩, True.intro⟩, step237286⟩, True.intro⟩, step237287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92143 : Forces 13 101 10 [2,1,0,9,0,5,0,7,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155414
  decide +kernel

theorem step92144 : Forces 13 101 10 [2,1,0,0,9,5,0,7,0,8,6,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step92145 : Forces 13 101 10 [2,1,0,0,0,5,9,7,0,8,6,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step92146 : Forces 13 101 10 [2,1,0,0,0,5,0,7,9,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44702 : Forces 13 101 9 [2,1,0,0,0,5,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step92141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92142⟩, step92143⟩, step92144⟩, True.intro⟩, step92145⟩, True.intro⟩, step92146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19845 : Forces 13 101 8 [2,1,0,0,0,5,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step44696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44697⟩, step44698⟩, step44699⟩, True.intro⟩, step44700⟩, True.intro⟩, step44701⟩, step44702⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
