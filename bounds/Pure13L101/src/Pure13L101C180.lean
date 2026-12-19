import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24517 : Forces 13 101 9 [1,2,0,0,6,0,7,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step24518 : Forces 13 101 9 [1,2,8,0,6,0,7,0,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x32caa4a0e44831468a41852082902),(2,p 0x154c8420318c)] ?_
  decide +kernel

theorem step106287 : Forces 13 101 11 [1,2,0,8,6,0,7,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step106288 : Forces 13 101 11 [1,2,10,8,6,0,7,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step171749 : Forces 13 101 12 [1,2,0,8,6,10,7,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step171750 : Forces 13 101 12 [1,2,11,8,6,10,7,0,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step259549 : Forces 13 101 13 [1,2,0,8,6,10,7,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259550 : Forces 13 101 13 [1,2,12,8,6,10,7,11,0,0,5,4] [] Required := by
  refine collision 1 5 5 8 28 ?_
  decide +kernel

theorem step259551 : Forces 13 101 13 [1,2,0,8,6,10,7,11,12,0,5,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step259552 : Forces 13 101 13 [1,2,0,8,6,10,7,11,0,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step171751 : Forces 13 101 12 [1,2,0,8,6,10,7,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step259549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259551⟩, step259552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259553 : Forces 13 101 13 [1,2,0,8,6,10,7,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259554 : Forces 13 101 13 [1,2,12,8,6,10,7,0,11,0,5,4] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step259555 : Forces 13 101 13 [1,2,0,8,6,10,7,12,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step259556 : Forces 13 101 13 [1,2,0,8,6,10,7,0,11,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step171752 : Forces 13 101 12 [1,2,0,8,6,10,7,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step259553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259555⟩, True.intro⟩, step259556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171753 : Forces 13 101 12 [1,2,0,8,6,10,7,0,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106289 : Forces 13 101 11 [1,2,0,8,6,10,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step171749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171751⟩, step171752⟩, step171753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171754 : Forces 13 101 12 [1,2,0,8,6,0,7,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171755 : Forces 13 101 12 [1,2,11,8,6,0,7,10,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step171756 : Forces 13 101 12 [1,2,0,8,6,11,7,10,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step259557 : Forces 13 101 13 [1,2,0,8,6,0,7,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259558 : Forces 13 101 13 [1,2,12,8,6,0,7,10,11,0,5,4] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step351826 : Forces 13 101 14 [1,2,0,8,6,12,7,10,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351827 : Forces 13 101 14 [1,2,13,8,6,12,7,10,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step351828 : Forces 13 101 14 [1,2,0,8,6,12,7,10,11,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step259559 : Forces 13 101 13 [1,2,0,8,6,12,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step351826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259560 : Forces 13 101 13 [1,2,0,8,6,0,7,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step171757 : Forces 13 101 12 [1,2,0,8,6,0,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step259557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259558⟩, True.intro⟩, True.intro⟩, step259559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259561 : Forces 13 101 13 [1,2,0,8,6,0,7,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step259562 : Forces 13 101 13 [1,2,12,8,6,0,7,10,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step351829 : Forces 13 101 14 [1,2,0,8,6,12,7,10,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step351830 : Forces 13 101 14 [1,2,13,8,6,12,7,10,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351831 : Forces 13 101 14 [1,2,0,8,6,12,7,10,13,11,5,4] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step259563 : Forces 13 101 13 [1,2,0,8,6,12,7,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step351829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351832 : Forces 13 101 14 [1,2,0,8,6,0,7,10,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step351833 : Forces 13 101 14 [1,2,13,8,6,0,7,10,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351834 : Forces 13 101 14 [1,2,0,8,6,13,7,10,12,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step259564 : Forces 13 101 13 [1,2,0,8,6,0,7,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step351832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351833⟩, True.intro⟩, True.intro⟩, step351834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171758 : Forces 13 101 12 [1,2,0,8,6,0,7,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step259561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259562⟩, True.intro⟩, True.intro⟩, step259563⟩, True.intro⟩, True.intro⟩, step259564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106290 : Forces 13 101 11 [1,2,0,8,6,0,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step171754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171755⟩, True.intro⟩, True.intro⟩, step171756⟩, True.intro⟩, True.intro⟩, step171757⟩, step171758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171759 : Forces 13 101 12 [1,2,0,8,6,0,7,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171760 : Forces 13 101 12 [1,2,11,8,6,0,7,0,10,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step259565 : Forces 13 101 13 [1,2,0,8,6,11,7,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259566 : Forces 13 101 13 [1,2,12,8,6,11,7,0,10,0,5,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step351835 : Forces 13 101 14 [1,2,0,8,6,11,7,12,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351836 : Forces 13 101 14 [1,2,13,8,6,11,7,12,10,0,5,4] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step351837 : Forces 13 101 14 [1,2,0,8,6,11,7,12,10,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step259567 : Forces 13 101 13 [1,2,0,8,6,11,7,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step351835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259568 : Forces 13 101 13 [1,2,0,8,6,11,7,0,10,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171761 : Forces 13 101 12 [1,2,0,8,6,11,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step259565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259567⟩, True.intro⟩, step259568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259569 : Forces 13 101 13 [1,2,0,8,6,0,7,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259570 : Forces 13 101 13 [1,2,12,8,6,0,7,11,10,0,5,4] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step259571 : Forces 13 101 13 [1,2,0,8,6,12,7,11,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step259572 : Forces 13 101 13 [1,2,0,8,6,0,7,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step171762 : Forces 13 101 12 [1,2,0,8,6,0,7,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step259569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259570⟩, True.intro⟩, True.intro⟩, step259571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259573 : Forces 13 101 13 [1,2,0,8,6,0,7,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259574 : Forces 13 101 13 [1,2,12,8,6,0,7,0,10,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step259575 : Forces 13 101 13 [1,2,0,8,6,12,7,0,10,11,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step351838 : Forces 13 101 14 [1,2,0,8,6,0,7,12,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step351839 : Forces 13 101 14 [1,2,13,8,6,0,7,12,10,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351840 : Forces 13 101 14 [1,2,0,8,6,13,7,12,10,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step259576 : Forces 13 101 13 [1,2,0,8,6,0,7,12,10,11,5,4] [] Required := by
  refine splitGap ?_ step351838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351839⟩, True.intro⟩, True.intro⟩, step351840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171763 : Forces 13 101 12 [1,2,0,8,6,0,7,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step259573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259574⟩, True.intro⟩, True.intro⟩, step259575⟩, True.intro⟩, step259576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106291 : Forces 13 101 11 [1,2,0,8,6,0,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step171759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171760⟩, True.intro⟩, True.intro⟩, step171761⟩, True.intro⟩, step171762⟩, True.intro⟩, step171763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171764 : Forces 13 101 12 [1,2,0,8,6,0,7,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171765 : Forces 13 101 12 [1,2,11,8,6,0,7,0,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step259577 : Forces 13 101 13 [1,2,0,8,6,11,7,0,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step259578 : Forces 13 101 13 [1,2,12,8,6,11,7,0,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259579 : Forces 13 101 13 [1,2,0,8,6,11,7,12,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step351841 : Forces 13 101 14 [1,2,0,8,6,11,7,0,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step351842 : Forces 13 101 14 [1,2,13,8,6,11,7,0,12,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step351843 : Forces 13 101 14 [1,2,0,8,6,11,7,13,12,10,5,4] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step259580 : Forces 13 101 13 [1,2,0,8,6,11,7,0,12,10,5,4] [] Required := by
  refine splitGap ?_ step351841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171766 : Forces 13 101 12 [1,2,0,8,6,11,7,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step259577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259579⟩, step259580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259581 : Forces 13 101 13 [1,2,0,8,6,0,7,11,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step259582 : Forces 13 101 13 [1,2,12,8,6,0,7,11,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259583 : Forces 13 101 13 [1,2,0,8,6,12,7,11,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step351844 : Forces 13 101 14 [1,2,0,8,6,0,7,11,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step351845 : Forces 13 101 14 [1,2,13,8,6,0,7,11,12,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step351846 : Forces 13 101 14 [1,2,0,8,6,13,7,11,12,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step259584 : Forces 13 101 13 [1,2,0,8,6,0,7,11,12,10,5,4] [] Required := by
  refine splitGap ?_ step351844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351845⟩, True.intro⟩, True.intro⟩, step351846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171767 : Forces 13 101 12 [1,2,0,8,6,0,7,11,0,10,5,4] [] Required := by
  refine splitGap ?_ step259581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259582⟩, True.intro⟩, True.intro⟩, step259583⟩, True.intro⟩, True.intro⟩, step259584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259585 : Forces 13 101 13 [1,2,0,8,6,0,7,0,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259586 : Forces 13 101 13 [1,2,12,8,6,0,7,0,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259587 : Forces 13 101 13 [1,2,0,8,6,12,7,0,11,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step259588 : Forces 13 101 13 [1,2,0,8,6,0,7,12,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step171768 : Forces 13 101 12 [1,2,0,8,6,0,7,0,11,10,5,4] [] Required := by
  refine splitGap ?_ step259585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259586⟩, True.intro⟩, True.intro⟩, step259587⟩, True.intro⟩, step259588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106292 : Forces 13 101 11 [1,2,0,8,6,0,7,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step171764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171765⟩, True.intro⟩, True.intro⟩, step171766⟩, True.intro⟩, step171767⟩, step171768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54965 : Forces 13 101 10 [1,2,0,8,6,0,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106288⟩, True.intro⟩, True.intro⟩, step106289⟩, True.intro⟩, step106290⟩, step106291⟩, step106292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24519 : Forces 13 101 9 [1,2,0,8,6,0,7,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54965
  decide +kernel

theorem step106293 : Forces 13 101 11 [1,2,0,0,6,8,7,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step106294 : Forces 13 101 11 [1,2,10,0,6,8,7,0,0,0,5,4] [] Required := by
  refine priced 4 [(1,p 0x6534c841c2908),(1,p 0x154c84202908)] ?_
  decide +kernel

theorem step171769 : Forces 13 101 12 [1,2,0,10,6,8,7,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step171770 : Forces 13 101 12 [1,2,11,10,6,8,7,0,0,0,5,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step259589 : Forces 13 101 13 [1,2,0,10,6,8,7,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259590 : Forces 13 101 13 [1,2,12,10,6,8,7,11,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step351847 : Forces 13 101 14 [1,2,0,10,6,8,7,11,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351848 : Forces 13 101 14 [1,2,13,10,6,8,7,11,12,0,5,4] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step351849 : Forces 13 101 14 [1,2,0,10,6,8,7,11,12,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step259591 : Forces 13 101 13 [1,2,0,10,6,8,7,11,12,0,5,4] [] Required := by
  refine splitGap ?_ step351847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259592 : Forces 13 101 13 [1,2,0,10,6,8,7,11,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step171771 : Forces 13 101 12 [1,2,0,10,6,8,7,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step259589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259591⟩, step259592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259593 : Forces 13 101 13 [1,2,0,10,6,8,7,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259594 : Forces 13 101 13 [1,2,12,10,6,8,7,0,11,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step351850 : Forces 13 101 14 [1,2,0,10,6,8,7,12,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351851 : Forces 13 101 14 [1,2,13,10,6,8,7,12,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step351852 : Forces 13 101 14 [1,2,0,10,6,8,7,12,11,13,5,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step259595 : Forces 13 101 13 [1,2,0,10,6,8,7,12,11,0,5,4] [] Required := by
  refine splitGap ?_ step351850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259596 : Forces 13 101 13 [1,2,0,10,6,8,7,0,11,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step171772 : Forces 13 101 12 [1,2,0,10,6,8,7,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step259593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259595⟩, True.intro⟩, step259596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171773 : Forces 13 101 12 [1,2,0,10,6,8,7,0,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106295 : Forces 13 101 11 [1,2,0,10,6,8,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step171769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171771⟩, step171772⟩, step171773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171774 : Forces 13 101 12 [1,2,0,0,6,8,7,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step171775 : Forces 13 101 12 [1,2,11,0,6,8,7,10,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step171776 : Forces 13 101 12 [1,2,0,11,6,8,7,10,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step171777 : Forces 13 101 12 [1,2,0,0,6,8,7,10,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step259597 : Forces 13 101 13 [1,2,0,0,6,8,7,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step259598 : Forces 13 101 13 [1,2,12,0,6,8,7,10,0,11,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step351853 : Forces 13 101 14 [1,2,0,12,6,8,7,10,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step351854 : Forces 13 101 14 [1,2,13,12,6,8,7,10,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351855 : Forces 13 101 14 [1,2,0,12,6,8,7,10,13,11,5,4] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step259599 : Forces 13 101 13 [1,2,0,12,6,8,7,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step351853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351856 : Forces 13 101 14 [1,2,0,0,6,8,7,10,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step351857 : Forces 13 101 14 [1,2,13,0,6,8,7,10,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step450511 : Forces 13 101 19 [1,2,0,13,6,8,7,10,12,11,5,4] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450512 : Forces 13 101 19 [1,2,18,13,6,8,7,10,12,11,5,4] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step449298 : Forces 13 101 18 [1,2,0,13,6,8,7,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step450511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444637 : Forces 13 101 17 [1,2,0,13,6,8,7,10,12,11,5,4] [] Required := by
  refine advance 6 8 ?_ step449298
  decide +kernel

theorem step432662 : Forces 13 101 16 [1,2,0,13,6,8,7,10,12,11,5,4] [] Required := by
  refine advance 9 11 ?_ step444637
  decide +kernel

theorem step405254 : Forces 13 101 15 [1,2,0,13,6,8,7,10,12,11,5,4] [] Required := by
  refine advance 5 7 ?_ step432662
  decide +kernel

theorem step351858 : Forces 13 101 14 [1,2,0,13,6,8,7,10,12,11,5,4] [] Required := by
  refine advance 4 6 ?_ step405254
  decide +kernel

theorem step259600 : Forces 13 101 13 [1,2,0,0,6,8,7,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step351856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351857⟩, step351858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171778 : Forces 13 101 12 [1,2,0,0,6,8,7,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step259597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259598⟩, step259599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106296 : Forces 13 101 11 [1,2,0,0,6,8,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step171774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171775⟩, step171776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171777⟩, step171778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171779 : Forces 13 101 12 [1,2,0,0,6,8,7,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step171780 : Forces 13 101 12 [1,2,11,0,6,8,7,0,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step259601 : Forces 13 101 13 [1,2,0,11,6,8,7,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259602 : Forces 13 101 13 [1,2,12,11,6,8,7,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step351859 : Forces 13 101 14 [1,2,0,11,6,8,7,12,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351860 : Forces 13 101 14 [1,2,13,11,6,8,7,12,10,0,5,4] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step351861 : Forces 13 101 14 [1,2,0,11,6,8,7,12,10,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step259603 : Forces 13 101 13 [1,2,0,11,6,8,7,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step351859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259604 : Forces 13 101 13 [1,2,0,11,6,8,7,0,10,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step171781 : Forces 13 101 12 [1,2,0,11,6,8,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step259601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259603⟩, True.intro⟩, step259604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171782 : Forces 13 101 12 [1,2,0,0,6,8,7,11,10,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step171783 : Forces 13 101 12 [1,2,0,0,6,8,7,0,10,11,5,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step106297 : Forces 13 101 11 [1,2,0,0,6,8,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step171779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171780⟩, step171781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171782⟩, True.intro⟩, step171783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106298 : Forces 13 101 11 [1,2,0,0,6,8,7,0,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step54966 : Forces 13 101 10 [1,2,0,0,6,8,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106294⟩, step106295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106296⟩, step106297⟩, step106298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24520 : Forces 13 101 9 [1,2,0,0,6,8,7,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54966
  decide +kernel

theorem step106299 : Forces 13 101 11 [1,2,0,0,6,0,7,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step106300 : Forces 13 101 11 [1,2,10,0,6,0,7,8,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step171784 : Forces 13 101 12 [1,2,0,10,6,0,7,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171785 : Forces 13 101 12 [1,2,11,10,6,0,7,8,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step259605 : Forces 13 101 13 [1,2,0,10,6,11,7,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step259606 : Forces 13 101 13 [1,2,12,10,6,11,7,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step259607 : Forces 13 101 13 [1,2,0,10,6,11,7,8,12,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259608 : Forces 13 101 13 [1,2,0,10,6,11,7,8,0,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171786 : Forces 13 101 12 [1,2,0,10,6,11,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step259605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259607⟩, step259608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259609 : Forces 13 101 13 [1,2,0,10,6,0,7,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259610 : Forces 13 101 13 [1,2,12,10,6,0,7,8,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step259611 : Forces 13 101 13 [1,2,0,10,6,12,7,8,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step259612 : Forces 13 101 13 [1,2,0,10,6,0,7,8,11,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step171787 : Forces 13 101 12 [1,2,0,10,6,0,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step259609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259610⟩, True.intro⟩, True.intro⟩, step259611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171788 : Forces 13 101 12 [1,2,0,10,6,0,7,8,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106301 : Forces 13 101 11 [1,2,0,10,6,0,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step171784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171785⟩, True.intro⟩, True.intro⟩, step171786⟩, True.intro⟩, True.intro⟩, step171787⟩, step171788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171789 : Forces 13 101 12 [1,2,0,0,6,10,7,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step171790 : Forces 13 101 12 [1,2,11,0,6,10,7,8,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step171791 : Forces 13 101 12 [1,2,0,11,6,10,7,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step259613 : Forces 13 101 13 [1,2,0,0,6,10,7,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step259614 : Forces 13 101 13 [1,2,12,0,6,10,7,8,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step351862 : Forces 13 101 14 [1,2,0,12,6,10,7,8,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351863 : Forces 13 101 14 [1,2,13,12,6,10,7,8,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step351864 : Forces 13 101 14 [1,2,0,12,6,10,7,8,11,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step259615 : Forces 13 101 13 [1,2,0,12,6,10,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step351862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259616 : Forces 13 101 13 [1,2,0,0,6,10,7,8,11,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step171792 : Forces 13 101 12 [1,2,0,0,6,10,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step259613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259614⟩, step259615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171793 : Forces 13 101 12 [1,2,0,0,6,10,7,8,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106302 : Forces 13 101 11 [1,2,0,0,6,10,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step171789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171790⟩, step171791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171792⟩, step171793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171794 : Forces 13 101 12 [1,2,0,0,6,0,7,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step259617 : Forces 13 101 13 [1,2,11,0,6,0,7,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step259618 : Forces 13 101 13 [1,2,11,12,6,0,7,8,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step259619 : Forces 13 101 13 [1,2,11,0,6,12,7,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step259620 : Forces 13 101 13 [1,2,11,0,6,0,7,8,10,12,5,4] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step171795 : Forces 13 101 12 [1,2,11,0,6,0,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step259617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step259618⟩, True.intro⟩, step259619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259621 : Forces 13 101 13 [1,2,0,11,6,0,7,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259622 : Forces 13 101 13 [1,2,12,11,6,0,7,8,10,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step259623 : Forces 13 101 13 [1,2,0,11,6,12,7,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step259624 : Forces 13 101 13 [1,2,0,11,6,0,7,8,10,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step171796 : Forces 13 101 12 [1,2,0,11,6,0,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step259621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259622⟩, True.intro⟩, True.intro⟩, step259623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171797 : Forces 13 101 12 [1,2,0,0,6,11,7,8,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step259625 : Forces 13 101 13 [1,2,0,0,6,0,7,8,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step259626 : Forces 13 101 13 [1,2,12,0,6,0,7,8,10,11,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step259627 : Forces 13 101 13 [1,2,0,12,6,0,7,8,10,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step259628 : Forces 13 101 13 [1,2,0,0,6,12,7,8,10,11,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step171798 : Forces 13 101 12 [1,2,0,0,6,0,7,8,10,11,5,4] [] Required := by
  refine splitGap ?_ step259625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259626⟩, step259627⟩, True.intro⟩, step259628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106303 : Forces 13 101 11 [1,2,0,0,6,0,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step171794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171795⟩, step171796⟩, True.intro⟩, step171797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106304 : Forces 13 101 11 [1,2,0,0,6,0,7,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step54967 : Forces 13 101 10 [1,2,0,0,6,0,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step106299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106300⟩, step106301⟩, True.intro⟩, step106302⟩, True.intro⟩, True.intro⟩, step106303⟩, step106304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24521 : Forces 13 101 9 [1,2,0,0,6,0,7,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54967
  decide +kernel

theorem step106305 : Forces 13 101 11 [1,2,0,0,6,0,7,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step171799 : Forces 13 101 12 [1,2,10,0,6,0,7,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step171800 : Forces 13 101 12 [1,2,10,11,6,0,7,0,8,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step405255 : Forces 13 101 15 [1,2,10,0,6,11,7,0,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405256 : Forces 13 101 15 [1,2,10,14,6,11,7,0,8,0,5,4] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step432663 : Forces 13 101 16 [1,2,10,0,6,11,7,14,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432664 : Forces 13 101 16 [1,2,10,15,6,11,7,14,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step432665 : Forces 13 101 16 [1,2,10,0,6,11,7,14,8,15,5,4] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step405257 : Forces 13 101 15 [1,2,10,0,6,11,7,14,8,0,5,4] [] Required := by
  refine splitGap ?_ step432663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432666 : Forces 13 101 16 [1,2,10,0,6,11,7,0,8,14,5,4] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step432667 : Forces 13 101 16 [1,2,10,15,6,11,7,0,8,14,5,4] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step432668 : Forces 13 101 16 [1,2,10,0,6,11,7,15,8,14,5,4] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step405258 : Forces 13 101 15 [1,2,10,0,6,11,7,0,8,14,5,4] [] Required := by
  refine splitGap ?_ step432666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351865 : Forces 13 101 14 [1,2,10,0,6,11,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step405255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405257⟩, True.intro⟩, step405258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259629 : Forces 13 101 13 [1,2,10,0,6,11,7,0,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step351865
  decide +kernel

theorem step171801 : Forces 13 101 12 [1,2,10,0,6,11,7,0,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step259629
  decide +kernel

theorem step405259 : Forces 13 101 15 [1,2,10,0,6,0,7,11,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step405260 : Forces 13 101 15 [1,2,10,14,6,0,7,11,8,0,5,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step432669 : Forces 13 101 16 [1,2,10,0,6,14,7,11,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432670 : Forces 13 101 16 [1,2,10,15,6,14,7,11,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step432671 : Forces 13 101 16 [1,2,10,0,6,14,7,11,8,15,5,4] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step405261 : Forces 13 101 15 [1,2,10,0,6,14,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step432669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405262 : Forces 13 101 15 [1,2,10,0,6,0,7,11,8,14,5,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step351866 : Forces 13 101 14 [1,2,10,0,6,0,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step405259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405260⟩, True.intro⟩, step405261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259630 : Forces 13 101 13 [1,2,10,0,6,0,7,11,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step351866
  decide +kernel

theorem step171802 : Forces 13 101 12 [1,2,10,0,6,0,7,11,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step259630
  decide +kernel

theorem step405263 : Forces 13 101 15 [1,2,10,0,6,0,7,0,8,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step405264 : Forces 13 101 15 [1,2,10,14,6,0,7,0,8,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step405265 : Forces 13 101 15 [1,2,10,0,6,14,7,0,8,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step432672 : Forces 13 101 16 [1,2,10,0,6,0,7,14,8,11,5,4] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step432673 : Forces 13 101 16 [1,2,10,15,6,0,7,14,8,11,5,4] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step432674 : Forces 13 101 16 [1,2,10,0,6,15,7,14,8,11,5,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step405266 : Forces 13 101 15 [1,2,10,0,6,0,7,14,8,11,5,4] [] Required := by
  refine splitGap ?_ step432672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432673⟩, True.intro⟩, step432674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351867 : Forces 13 101 14 [1,2,10,0,6,0,7,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step405263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405264⟩, True.intro⟩, step405265⟩, True.intro⟩, step405266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259631 : Forces 13 101 13 [1,2,10,0,6,0,7,0,8,11,5,4] [] Required := by
  refine advance 0 3 ?_ step351867
  decide +kernel

theorem step171803 : Forces 13 101 12 [1,2,10,0,6,0,7,0,8,11,5,4] [] Required := by
  refine advance 1 3 ?_ step259631
  decide +kernel

theorem step106306 : Forces 13 101 11 [1,2,10,0,6,0,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step171799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171800⟩, True.intro⟩, step171801⟩, True.intro⟩, step171802⟩, True.intro⟩, step171803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171804 : Forces 13 101 12 [1,2,0,10,6,0,7,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171805 : Forces 13 101 12 [1,2,11,10,6,0,7,0,8,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step259632 : Forces 13 101 13 [1,2,0,10,6,11,7,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259633 : Forces 13 101 13 [1,2,12,10,6,11,7,0,8,0,5,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step259634 : Forces 13 101 13 [1,2,0,10,6,11,7,12,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259635 : Forces 13 101 13 [1,2,0,10,6,11,7,0,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171806 : Forces 13 101 12 [1,2,0,10,6,11,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step259632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259634⟩, True.intro⟩, step259635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259636 : Forces 13 101 13 [1,2,0,10,6,0,7,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259637 : Forces 13 101 13 [1,2,12,10,6,0,7,11,8,0,5,4] [] Required := by
  refine priced 10003 [(1429,p 0x64c52452904473143188),(1428,p 0x318c)] ?_
  decide +kernel

theorem step259638 : Forces 13 101 13 [1,2,0,10,6,12,7,11,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step259639 : Forces 13 101 13 [1,2,0,10,6,0,7,11,8,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step171807 : Forces 13 101 12 [1,2,0,10,6,0,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step259636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259637⟩, True.intro⟩, True.intro⟩, step259638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171808 : Forces 13 101 12 [1,2,0,10,6,0,7,0,8,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106307 : Forces 13 101 11 [1,2,0,10,6,0,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step171804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171805⟩, True.intro⟩, True.intro⟩, step171806⟩, True.intro⟩, step171807⟩, True.intro⟩, step171808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171809 : Forces 13 101 12 [1,2,0,0,6,10,7,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step259640 : Forces 13 101 13 [1,2,11,0,6,10,7,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step259641 : Forces 13 101 13 [1,2,11,12,6,10,7,0,8,0,5,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step432675 : Forces 13 101 16 [1,2,11,0,6,10,7,12,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432676 : Forces 13 101 16 [1,2,11,15,6,10,7,12,8,0,5,4] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step432677 : Forces 13 101 16 [1,2,11,0,6,10,7,12,8,15,5,4] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step405267 : Forces 13 101 15 [1,2,11,0,6,10,7,12,8,0,5,4] [] Required := by
  refine splitGap ?_ step432675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351868 : Forces 13 101 14 [1,2,11,0,6,10,7,12,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step405267
  decide +kernel

theorem step259642 : Forces 13 101 13 [1,2,11,0,6,10,7,12,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step351868
  decide +kernel

theorem step259643 : Forces 13 101 13 [1,2,11,0,6,10,7,0,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step171810 : Forces 13 101 12 [1,2,11,0,6,10,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step259640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step259641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259642⟩, True.intro⟩, step259643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171811 : Forces 13 101 12 [1,2,0,11,6,10,7,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step259644 : Forces 13 101 13 [1,2,0,0,6,10,7,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step351869 : Forces 13 101 14 [1,2,12,0,6,10,7,11,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step351870 : Forces 13 101 14 [1,2,12,13,6,10,7,11,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step351871 : Forces 13 101 14 [1,2,12,0,6,10,7,11,8,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step259645 : Forces 13 101 13 [1,2,12,0,6,10,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step351869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step351870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259646 : Forces 13 101 13 [1,2,0,12,6,10,7,11,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259647 : Forces 13 101 13 [1,2,0,0,6,10,7,11,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step171812 : Forces 13 101 12 [1,2,0,0,6,10,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step259644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259645⟩, step259646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171813 : Forces 13 101 12 [1,2,0,0,6,10,7,0,8,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106308 : Forces 13 101 11 [1,2,0,0,6,10,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step171809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171810⟩, step171811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171812⟩, True.intro⟩, step171813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171814 : Forces 13 101 12 [1,2,0,0,6,0,7,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step259648 : Forces 13 101 13 [1,2,11,0,6,0,7,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step259649 : Forces 13 101 13 [1,2,11,12,6,0,7,10,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step259650 : Forces 13 101 13 [1,2,11,0,6,12,7,10,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step259651 : Forces 13 101 13 [1,2,11,0,6,0,7,10,8,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step171815 : Forces 13 101 12 [1,2,11,0,6,0,7,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step259648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step259649⟩, True.intro⟩, step259650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171816 : Forces 13 101 12 [1,2,0,11,6,0,7,10,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step171817 : Forces 13 101 12 [1,2,0,0,6,11,7,10,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step259652 : Forces 13 101 13 [1,2,0,0,6,0,7,10,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step259653 : Forces 13 101 13 [1,2,12,0,6,0,7,10,8,11,5,4] [] Required := by
  refine priced 11 [(1,p 0x4c831468a41852082902),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step259654 : Forces 13 101 13 [1,2,0,12,6,0,7,10,8,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step259655 : Forces 13 101 13 [1,2,0,0,6,12,7,10,8,11,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step171818 : Forces 13 101 12 [1,2,0,0,6,0,7,10,8,11,5,4] [] Required := by
  refine splitGap ?_ step259652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259653⟩, step259654⟩, True.intro⟩, step259655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106309 : Forces 13 101 11 [1,2,0,0,6,0,7,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step171814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171815⟩, step171816⟩, True.intro⟩, step171817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171819 : Forces 13 101 12 [1,2,0,0,6,0,7,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step171820 : Forces 13 101 12 [1,2,11,0,6,0,7,0,8,10,5,4] [] Required := by
  refine priced 10001 [(435,p 0x2a4a0e3c731458a41852082902),(435,p 0x26420e3c731458841842082102),(2173,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step259656 : Forces 13 101 13 [1,2,0,11,6,0,7,0,8,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259657 : Forces 13 101 13 [1,2,12,11,6,0,7,0,8,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259658 : Forces 13 101 13 [1,2,0,11,6,12,7,0,8,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step259659 : Forces 13 101 13 [1,2,0,11,6,0,7,12,8,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step171821 : Forces 13 101 12 [1,2,0,11,6,0,7,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step259656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259657⟩, True.intro⟩, True.intro⟩, step259658⟩, True.intro⟩, step259659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171822 : Forces 13 101 12 [1,2,0,0,6,11,7,0,8,10,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step171823 : Forces 13 101 12 [1,2,0,0,6,0,7,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106310 : Forces 13 101 11 [1,2,0,0,6,0,7,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step171819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171820⟩, step171821⟩, True.intro⟩, step171822⟩, True.intro⟩, step171823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54968 : Forces 13 101 10 [1,2,0,0,6,0,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step106305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106306⟩, step106307⟩, True.intro⟩, step106308⟩, True.intro⟩, step106309⟩, True.intro⟩, step106310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24522 : Forces 13 101 9 [1,2,0,0,6,0,7,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54968
  decide +kernel

theorem step106311 : Forces 13 101 11 [1,2,0,0,6,0,7,0,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step106312 : Forces 13 101 11 [1,2,10,0,6,0,7,0,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step171824 : Forces 13 101 12 [1,2,0,10,6,0,7,0,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171825 : Forces 13 101 12 [1,2,11,10,6,0,7,0,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171826 : Forces 13 101 12 [1,2,0,10,6,11,7,0,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step259660 : Forces 13 101 13 [1,2,0,10,6,0,7,11,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step259661 : Forces 13 101 13 [1,2,12,10,6,0,7,11,0,8,5,4] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step259662 : Forces 13 101 13 [1,2,0,10,6,12,7,11,0,8,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step405268 : Forces 13 101 15 [1,2,0,10,6,0,7,11,12,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405269 : Forces 13 101 15 [1,2,14,10,6,0,7,11,12,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405270 : Forces 13 101 15 [1,2,0,10,6,14,7,11,12,8,5,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step351872 : Forces 13 101 14 [1,2,0,10,6,0,7,11,12,8,5,4] [] Required := by
  refine splitGap ?_ step405268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405269⟩, True.intro⟩, True.intro⟩, step405270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259663 : Forces 13 101 13 [1,2,0,10,6,0,7,11,12,8,5,4] [] Required := by
  refine advance 9 11 ?_ step351872
  decide +kernel

theorem step171827 : Forces 13 101 12 [1,2,0,10,6,0,7,11,0,8,5,4] [] Required := by
  refine splitGap ?_ step259660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259661⟩, True.intro⟩, True.intro⟩, step259662⟩, True.intro⟩, True.intro⟩, step259663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259664 : Forces 13 101 13 [1,2,0,10,6,0,7,0,11,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259665 : Forces 13 101 13 [1,2,12,10,6,0,7,0,11,8,5,4] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step259666 : Forces 13 101 13 [1,2,0,10,6,12,7,0,11,8,5,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step259667 : Forces 13 101 13 [1,2,0,10,6,0,7,12,11,8,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step171828 : Forces 13 101 12 [1,2,0,10,6,0,7,0,11,8,5,4] [] Required := by
  refine splitGap ?_ step259664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259665⟩, True.intro⟩, True.intro⟩, step259666⟩, True.intro⟩, step259667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106313 : Forces 13 101 11 [1,2,0,10,6,0,7,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step171824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171825⟩, True.intro⟩, True.intro⟩, step171826⟩, True.intro⟩, step171827⟩, step171828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106314 : Forces 13 101 11 [1,2,0,0,6,10,7,0,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step106315 : Forces 13 101 11 [1,2,0,0,6,0,7,10,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step171829 : Forces 13 101 12 [1,2,0,0,6,0,7,0,10,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step171830 : Forces 13 101 12 [1,2,11,0,6,0,7,0,10,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171831 : Forces 13 101 12 [1,2,0,11,6,0,7,0,10,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step171832 : Forces 13 101 12 [1,2,0,0,6,11,7,0,10,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step171833 : Forces 13 101 12 [1,2,0,0,6,0,7,11,10,8,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step106316 : Forces 13 101 11 [1,2,0,0,6,0,7,0,10,8,5,4] [] Required := by
  refine splitGap ?_ step171829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171830⟩, step171831⟩, True.intro⟩, step171832⟩, True.intro⟩, step171833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54969 : Forces 13 101 10 [1,2,0,0,6,0,7,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step106311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106312⟩, step106313⟩, True.intro⟩, step106314⟩, True.intro⟩, step106315⟩, step106316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24523 : Forces 13 101 9 [1,2,0,0,6,0,7,0,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step54969
  decide +kernel

theorem step11049 : Forces 13 101 8 [1,2,0,0,6,0,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step24517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24518⟩, step24519⟩, True.intro⟩, step24520⟩, True.intro⟩, step24521⟩, step24522⟩, step24523⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
