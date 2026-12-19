import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24377 : Forces 13 101 9 [1,2,0,0,0,0,6,7,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step24378 : Forces 13 101 9 [1,2,8,0,0,0,6,7,0,5,0,4] [] Required := by
  refine priced 10002 [(323,p 0x64c5a8c96940a49c8a268a41852082902),(1290,p 0x64c5a8a94940949c89e58841842082102),(645,p 0xc98b5094a47962108)] ?_
  decide +kernel

theorem step54714 : Forces 13 101 10 [1,2,0,8,0,0,6,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step54715 : Forces 13 101 10 [1,2,9,8,0,0,6,7,0,5,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step54716 : Forces 13 101 10 [1,2,0,8,9,0,6,7,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105788 : Forces 13 101 11 [1,2,0,8,0,9,6,7,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105789 : Forces 13 101 11 [1,2,10,8,0,9,6,7,0,5,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step105790 : Forces 13 101 11 [1,2,0,8,10,9,6,7,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105791 : Forces 13 101 11 [1,2,0,8,0,9,6,7,10,5,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step105792 : Forces 13 101 11 [1,2,0,8,0,9,6,7,0,5,10,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step54717 : Forces 13 101 10 [1,2,0,8,0,9,6,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step105788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105789⟩, True.intro⟩, step105790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105791⟩, True.intro⟩, step105792⟩, True.intro⟩
  decide +kernel

theorem step54718 : Forces 13 101 10 [1,2,0,8,0,0,6,7,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step54719 : Forces 13 101 10 [1,2,0,8,0,0,6,7,0,5,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step24379 : Forces 13 101 9 [1,2,0,8,0,0,6,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step54714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54715⟩, True.intro⟩, step54716⟩, step54717⟩, True.intro⟩, True.intro⟩, step54718⟩, True.intro⟩, step54719⟩, True.intro⟩
  decide +kernel

theorem step54720 : Forces 13 101 10 [1,2,0,0,8,0,6,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step54721 : Forces 13 101 10 [1,2,9,0,8,0,6,7,0,5,0,4] [] Required := by
  refine priced 20 [(2,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x19316a2a4a503c63142108),(1,p 0x64c5a84a523c63142108)] ?_
  decide +kernel

theorem step54722 : Forces 13 101 10 [1,2,0,9,8,0,6,7,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105793 : Forces 13 101 11 [1,2,0,0,8,9,6,7,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step105794 : Forces 13 101 11 [1,2,10,0,8,9,6,7,0,5,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step105795 : Forces 13 101 11 [1,2,0,10,8,9,6,7,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105796 : Forces 13 101 11 [1,2,0,0,8,9,6,7,10,5,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step105797 : Forces 13 101 11 [1,2,0,0,8,9,6,7,0,5,10,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step54723 : Forces 13 101 10 [1,2,0,0,8,9,6,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step105793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105794⟩, step105795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105796⟩, True.intro⟩, step105797⟩, True.intro⟩
  decide +kernel

theorem step54724 : Forces 13 101 10 [1,2,0,0,8,0,6,7,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step54725 : Forces 13 101 10 [1,2,0,0,8,0,6,7,0,5,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step24380 : Forces 13 101 9 [1,2,0,0,8,0,6,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step54720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54721⟩, step54722⟩, True.intro⟩, step54723⟩, True.intro⟩, True.intro⟩, step54724⟩, True.intro⟩, step54725⟩, True.intro⟩
  decide +kernel

theorem step54726 : Forces 13 101 10 [1,2,0,0,0,8,6,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step54727 : Forces 13 101 10 [1,2,9,0,0,8,6,7,0,5,0,4] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(833,p 0xc98b51325281a2908)] ?_
  decide +kernel

theorem step105798 : Forces 13 101 11 [1,2,0,9,0,8,6,7,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105799 : Forces 13 101 11 [1,2,10,9,0,8,6,7,0,5,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step105800 : Forces 13 101 11 [1,2,0,9,10,8,6,7,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105801 : Forces 13 101 11 [1,2,0,9,0,8,6,7,10,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step105802 : Forces 13 101 11 [1,2,0,9,0,8,6,7,0,5,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step54728 : Forces 13 101 10 [1,2,0,9,0,8,6,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step105798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105799⟩, True.intro⟩, step105800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105801⟩, True.intro⟩, step105802⟩, True.intro⟩
  decide +kernel

theorem step54729 : Forces 13 101 10 [1,2,0,0,9,8,6,7,0,5,0,4] [] Required := by
  refine priced 10003 [(667,p 0x19316a325a5029271293112c518828c2),(666,p 0x64c5a8a92940b1c318818c2),(667,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step54730 : Forces 13 101 10 [1,2,0,0,0,8,6,7,9,5,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step54731 : Forces 13 101 10 [1,2,0,0,0,8,6,7,0,5,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step24381 : Forces 13 101 9 [1,2,0,0,0,8,6,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step54726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54727⟩, step54728⟩, step54729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54730⟩, True.intro⟩, step54731⟩, True.intro⟩
  decide +kernel

theorem step24382 : Forces 13 101 9 [1,2,0,0,0,0,6,7,8,5,0,4] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step24383 : Forces 13 101 9 [1,2,0,0,0,0,6,7,0,5,8,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step11018 : Forces 13 101 8 [1,2,0,0,0,0,6,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step24377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24378⟩, step24379⟩, step24380⟩, step24381⟩, True.intro⟩, True.intro⟩, step24382⟩, True.intro⟩, step24383⟩, True.intro⟩
  decide +kernel

theorem step11019 : Forces 13 101 8 [1,2,0,0,0,0,6,0,7,5,0,4] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a4a9283913cd24418820c2)] ?_
  decide +kernel

theorem step24384 : Forces 13 101 9 [1,2,0,0,0,0,6,0,0,5,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step24385 : Forces 13 101 9 [1,2,8,0,0,0,6,0,0,5,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step54732 : Forces 13 101 10 [1,2,0,8,0,0,6,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step54733 : Forces 13 101 10 [1,2,9,8,0,0,6,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105803 : Forces 13 101 11 [1,2,0,8,9,0,6,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105804 : Forces 13 101 11 [1,2,10,8,9,0,6,0,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105805 : Forces 13 101 11 [1,2,0,8,9,10,6,0,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step105806 : Forces 13 101 11 [1,2,0,8,9,0,6,10,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step351177 : Forces 13 101 14 [1,2,0,8,9,0,6,0,10,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step351178 : Forces 13 101 14 [1,2,13,8,9,0,6,0,10,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351179 : Forces 13 101 14 [1,2,0,8,9,13,6,0,10,5,7,4] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step351180 : Forces 13 101 14 [1,2,0,8,9,0,6,13,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step258650 : Forces 13 101 13 [1,2,0,8,9,0,6,0,10,5,7,4] [] Required := by
  refine splitGap ?_ step351177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351178⟩, True.intro⟩, True.intro⟩, step351179⟩, True.intro⟩, step351180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171093 : Forces 13 101 12 [1,2,0,8,9,0,6,0,10,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258650
  decide +kernel

theorem step105807 : Forces 13 101 11 [1,2,0,8,9,0,6,0,10,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171093
  decide +kernel

theorem step54734 : Forces 13 101 10 [1,2,0,8,9,0,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105804⟩, True.intro⟩, True.intro⟩, step105805⟩, True.intro⟩, step105806⟩, step105807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105808 : Forces 13 101 11 [1,2,0,8,0,9,6,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step105809 : Forces 13 101 11 [1,2,10,8,0,9,6,0,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351181 : Forces 13 101 14 [1,2,0,8,10,9,6,0,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351182 : Forces 13 101 14 [1,2,13,8,10,9,6,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351183 : Forces 13 101 14 [1,2,0,8,10,9,6,13,0,5,7,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step351184 : Forces 13 101 14 [1,2,0,8,10,9,6,0,13,5,7,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step258651 : Forces 13 101 13 [1,2,0,8,10,9,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step351181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351183⟩, step351184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171094 : Forces 13 101 12 [1,2,0,8,10,9,6,0,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258651
  decide +kernel

theorem step105810 : Forces 13 101 11 [1,2,0,8,10,9,6,0,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171094
  decide +kernel

theorem step105811 : Forces 13 101 11 [1,2,0,8,0,9,6,10,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step105812 : Forces 13 101 11 [1,2,0,8,0,9,6,0,10,5,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step54735 : Forces 13 101 10 [1,2,0,8,0,9,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105809⟩, True.intro⟩, step105810⟩, True.intro⟩, True.intro⟩, step105811⟩, step105812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105813 : Forces 13 101 11 [1,2,0,8,0,0,6,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step105814 : Forces 13 101 11 [1,2,10,8,0,0,6,9,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351185 : Forces 13 101 14 [1,2,0,8,10,0,6,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351186 : Forces 13 101 14 [1,2,13,8,10,0,6,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404923 : Forces 13 101 15 [1,2,0,8,10,13,6,9,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404924 : Forces 13 101 15 [1,2,14,8,10,13,6,9,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404925 : Forces 13 101 15 [1,2,0,8,10,13,6,9,14,5,7,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step351187 : Forces 13 101 14 [1,2,0,8,10,13,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step404923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351188 : Forces 13 101 14 [1,2,0,8,10,0,6,9,13,5,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step258652 : Forces 13 101 13 [1,2,0,8,10,0,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step351185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351186⟩, True.intro⟩, True.intro⟩, step351187⟩, True.intro⟩, True.intro⟩, step351188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171095 : Forces 13 101 12 [1,2,0,8,10,0,6,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258652
  decide +kernel

theorem step105815 : Forces 13 101 11 [1,2,0,8,10,0,6,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171095
  decide +kernel

theorem step105816 : Forces 13 101 11 [1,2,0,8,0,10,6,9,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step105817 : Forces 13 101 11 [1,2,0,8,0,0,6,9,10,5,7,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step54736 : Forces 13 101 10 [1,2,0,8,0,0,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step105813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105814⟩, True.intro⟩, step105815⟩, step105816⟩, True.intro⟩, True.intro⟩, step105817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54737 : Forces 13 101 10 [1,2,0,8,0,0,6,0,9,5,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step24386 : Forces 13 101 9 [1,2,0,8,0,0,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step54732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54733⟩, True.intro⟩, step54734⟩, step54735⟩, True.intro⟩, step54736⟩, step54737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54738 : Forces 13 101 10 [1,2,0,0,8,0,6,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54739 : Forces 13 101 10 [1,2,9,0,8,0,6,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105818 : Forces 13 101 11 [1,2,0,9,8,0,6,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105819 : Forces 13 101 11 [1,2,10,9,8,0,6,0,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105820 : Forces 13 101 11 [1,2,0,9,8,10,6,0,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step105821 : Forces 13 101 11 [1,2,0,9,8,0,6,10,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step351189 : Forces 13 101 14 [1,2,0,9,8,0,6,0,10,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step351190 : Forces 13 101 14 [1,2,13,9,8,0,6,0,10,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404926 : Forces 13 101 15 [1,2,0,9,8,13,6,0,10,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step404927 : Forces 13 101 15 [1,2,14,9,8,13,6,0,10,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404928 : Forces 13 101 15 [1,2,0,9,8,13,6,14,10,5,7,4] [] Required := by
  refine collision 3 7 7 11 36 ?_
  decide +kernel

theorem step351191 : Forces 13 101 14 [1,2,0,9,8,13,6,0,10,5,7,4] [] Required := by
  refine splitGap ?_ step404926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351192 : Forces 13 101 14 [1,2,0,9,8,0,6,13,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step258653 : Forces 13 101 13 [1,2,0,9,8,0,6,0,10,5,7,4] [] Required := by
  refine splitGap ?_ step351189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351190⟩, True.intro⟩, True.intro⟩, step351191⟩, True.intro⟩, step351192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171096 : Forces 13 101 12 [1,2,0,9,8,0,6,0,10,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258653
  decide +kernel

theorem step105822 : Forces 13 101 11 [1,2,0,9,8,0,6,0,10,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171096
  decide +kernel

theorem step54740 : Forces 13 101 10 [1,2,0,9,8,0,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105819⟩, True.intro⟩, True.intro⟩, step105820⟩, True.intro⟩, step105821⟩, step105822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54741 : Forces 13 101 10 [1,2,0,0,8,9,6,0,0,5,7,4] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6)] ?_
  decide +kernel

theorem step105823 : Forces 13 101 11 [1,2,0,0,8,0,6,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step105824 : Forces 13 101 11 [1,2,10,0,8,0,6,9,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351193 : Forces 13 101 14 [1,2,0,10,8,0,6,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351194 : Forces 13 101 14 [1,2,13,10,8,0,6,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404929 : Forces 13 101 15 [1,2,0,10,8,13,6,9,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404930 : Forces 13 101 15 [1,2,14,10,8,13,6,9,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404931 : Forces 13 101 15 [1,2,0,10,8,13,6,9,14,5,7,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step351195 : Forces 13 101 14 [1,2,0,10,8,13,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step404929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351196 : Forces 13 101 14 [1,2,0,10,8,0,6,9,13,5,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step258654 : Forces 13 101 13 [1,2,0,10,8,0,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step351193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351194⟩, True.intro⟩, True.intro⟩, step351195⟩, True.intro⟩, True.intro⟩, step351196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171097 : Forces 13 101 12 [1,2,0,10,8,0,6,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258654
  decide +kernel

theorem step105825 : Forces 13 101 11 [1,2,0,10,8,0,6,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171097
  decide +kernel

theorem step105826 : Forces 13 101 11 [1,2,0,0,8,10,6,9,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step105827 : Forces 13 101 11 [1,2,0,0,8,0,6,9,10,5,7,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step54742 : Forces 13 101 10 [1,2,0,0,8,0,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step105823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105824⟩, step105825⟩, True.intro⟩, step105826⟩, True.intro⟩, True.intro⟩, step105827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54743 : Forces 13 101 10 [1,2,0,0,8,0,6,0,9,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0x4c841c78c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step24387 : Forces 13 101 9 [1,2,0,0,8,0,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step54738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54739⟩, step54740⟩, True.intro⟩, step54741⟩, True.intro⟩, step54742⟩, step54743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54744 : Forces 13 101 10 [1,2,0,0,0,8,6,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step54745 : Forces 13 101 10 [1,2,9,0,0,8,6,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105828 : Forces 13 101 11 [1,2,0,9,0,8,6,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step105829 : Forces 13 101 11 [1,2,10,9,0,8,6,0,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351197 : Forces 13 101 14 [1,2,0,9,10,8,6,0,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351198 : Forces 13 101 14 [1,2,13,9,10,8,6,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351199 : Forces 13 101 14 [1,2,0,9,10,8,6,13,0,5,7,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step351200 : Forces 13 101 14 [1,2,0,9,10,8,6,0,13,5,7,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step258655 : Forces 13 101 13 [1,2,0,9,10,8,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step351197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351199⟩, step351200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171098 : Forces 13 101 12 [1,2,0,9,10,8,6,0,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258655
  decide +kernel

theorem step105830 : Forces 13 101 11 [1,2,0,9,10,8,6,0,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171098
  decide +kernel

theorem step105831 : Forces 13 101 11 [1,2,0,9,0,8,6,10,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step105832 : Forces 13 101 11 [1,2,0,9,0,8,6,0,10,5,7,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e21061e314824418820c2),(834,p 0x264a0e21061e314824418820c2),(833,p 0x8420314a)] ?_
  decide +kernel

theorem step54746 : Forces 13 101 10 [1,2,0,9,0,8,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105829⟩, True.intro⟩, step105830⟩, True.intro⟩, True.intro⟩, step105831⟩, step105832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54747 : Forces 13 101 10 [1,2,0,0,9,8,6,0,0,5,7,4] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6)] ?_
  decide +kernel

theorem step105833 : Forces 13 101 11 [1,2,0,0,0,8,6,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step105834 : Forces 13 101 11 [1,2,10,0,0,8,6,9,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351201 : Forces 13 101 14 [1,2,0,10,0,8,6,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351202 : Forces 13 101 14 [1,2,13,10,0,8,6,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351203 : Forces 13 101 14 [1,2,0,10,13,8,6,9,0,5,7,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step351204 : Forces 13 101 14 [1,2,0,10,0,8,6,9,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step258656 : Forces 13 101 13 [1,2,0,10,0,8,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step351201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351202⟩, True.intro⟩, step351203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171099 : Forces 13 101 12 [1,2,0,10,0,8,6,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258656
  decide +kernel

theorem step105835 : Forces 13 101 11 [1,2,0,10,0,8,6,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171099
  decide +kernel

theorem step105836 : Forces 13 101 11 [1,2,0,0,10,8,6,9,0,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0x1294891c318818c2),(6667,p 0x94a42108)] ?_
  decide +kernel

theorem step105837 : Forces 13 101 11 [1,2,0,0,0,8,6,9,10,5,7,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step54748 : Forces 13 101 10 [1,2,0,0,0,8,6,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step105833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105834⟩, step105835⟩, step105836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54749 : Forces 13 101 10 [1,2,0,0,0,8,6,0,9,5,7,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step24388 : Forces 13 101 9 [1,2,0,0,0,8,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step54744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54745⟩, step54746⟩, step54747⟩, True.intro⟩, True.intro⟩, step54748⟩, step54749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54750 : Forces 13 101 10 [1,2,0,0,0,0,6,8,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step54751 : Forces 13 101 10 [1,2,9,0,0,0,6,8,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105838 : Forces 13 101 11 [1,2,0,9,0,0,6,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step105839 : Forces 13 101 11 [1,2,10,9,0,0,6,8,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351205 : Forces 13 101 14 [1,2,0,9,10,0,6,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351206 : Forces 13 101 14 [1,2,13,9,10,0,6,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351207 : Forces 13 101 14 [1,2,0,9,10,13,6,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step351208 : Forces 13 101 14 [1,2,0,9,10,0,6,8,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step258657 : Forces 13 101 13 [1,2,0,9,10,0,6,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step351205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351206⟩, True.intro⟩, True.intro⟩, step351207⟩, True.intro⟩, True.intro⟩, step351208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171100 : Forces 13 101 12 [1,2,0,9,10,0,6,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258657
  decide +kernel

theorem step105840 : Forces 13 101 11 [1,2,0,9,10,0,6,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171100
  decide +kernel

theorem step105841 : Forces 13 101 11 [1,2,0,9,0,10,6,8,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step105842 : Forces 13 101 11 [1,2,0,9,0,0,6,8,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step54752 : Forces 13 101 10 [1,2,0,9,0,0,6,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step105838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105839⟩, True.intro⟩, step105840⟩, step105841⟩, True.intro⟩, True.intro⟩, step105842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105843 : Forces 13 101 11 [1,2,0,0,9,0,6,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step105844 : Forces 13 101 11 [1,2,10,0,9,0,6,8,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351209 : Forces 13 101 14 [1,2,0,10,9,0,6,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351210 : Forces 13 101 14 [1,2,13,10,9,0,6,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351211 : Forces 13 101 14 [1,2,0,10,9,13,6,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step351212 : Forces 13 101 14 [1,2,0,10,9,0,6,8,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step258658 : Forces 13 101 13 [1,2,0,10,9,0,6,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step351209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351210⟩, True.intro⟩, True.intro⟩, step351211⟩, True.intro⟩, True.intro⟩, step351212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171101 : Forces 13 101 12 [1,2,0,10,9,0,6,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258658
  decide +kernel

theorem step105845 : Forces 13 101 11 [1,2,0,10,9,0,6,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171101
  decide +kernel

theorem step105846 : Forces 13 101 11 [1,2,0,0,9,10,6,8,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step105847 : Forces 13 101 11 [1,2,0,0,9,0,6,8,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step54753 : Forces 13 101 10 [1,2,0,0,9,0,6,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step105843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105844⟩, step105845⟩, True.intro⟩, step105846⟩, True.intro⟩, True.intro⟩, step105847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105848 : Forces 13 101 11 [1,2,0,0,0,9,6,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step105849 : Forces 13 101 11 [1,2,10,0,0,9,6,8,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351213 : Forces 13 101 14 [1,2,0,10,0,9,6,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351214 : Forces 13 101 14 [1,2,13,10,0,9,6,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351215 : Forces 13 101 14 [1,2,0,10,13,9,6,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step351216 : Forces 13 101 14 [1,2,0,10,0,9,6,8,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step258659 : Forces 13 101 13 [1,2,0,10,0,9,6,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step351213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351214⟩, True.intro⟩, step351215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171102 : Forces 13 101 12 [1,2,0,10,0,9,6,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258659
  decide +kernel

theorem step105850 : Forces 13 101 11 [1,2,0,10,0,9,6,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171102
  decide +kernel

theorem step105851 : Forces 13 101 11 [1,2,0,0,10,9,6,8,0,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step105852 : Forces 13 101 11 [1,2,0,0,0,9,6,8,10,5,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step54754 : Forces 13 101 10 [1,2,0,0,0,9,6,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step105848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105849⟩, step105850⟩, step105851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54755 : Forces 13 101 10 [1,2,0,0,0,0,6,8,9,5,7,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step24389 : Forces 13 101 9 [1,2,0,0,0,0,6,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step54750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54751⟩, step54752⟩, step54753⟩, step54754⟩, True.intro⟩, True.intro⟩, step54755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24390 : Forces 13 101 9 [1,2,0,0,0,0,6,0,8,5,7,4] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step11020 : Forces 13 101 8 [1,2,0,0,0,0,6,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step24384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24385⟩, step24386⟩, step24387⟩, step24388⟩, True.intro⟩, step24389⟩, step24390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11021 : Forces 13 101 8 [1,2,0,0,0,0,0,6,0,5,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step11022 : Forces 13 101 8 [1,2,7,0,0,0,0,6,0,5,0,4] [] Required := by
  refine priced 10001 [(253,p 0xc98b51931282a9a268c41852082902),(380,p 0xc98b5192d282a8a268a41852082902),(759,p 0xc98b51529282289a58841842082102),(254,p 0xc98b51525282279a2108),(886,p 0xb5ac79a294a),(379,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step24391 : Forces 13 101 9 [1,2,0,7,0,0,0,6,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step24392 : Forces 13 101 9 [1,2,8,7,0,0,0,6,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step24393 : Forces 13 101 9 [1,2,0,7,8,0,0,6,0,5,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step54756 : Forces 13 101 10 [1,2,0,7,0,8,0,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54757 : Forces 13 101 10 [1,2,9,7,0,8,0,6,0,5,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step54758 : Forces 13 101 10 [1,2,0,7,9,8,0,6,0,5,0,4] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step105853 : Forces 13 101 11 [1,2,0,7,0,8,9,6,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105854 : Forces 13 101 11 [1,2,10,7,0,8,9,6,0,5,0,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step105855 : Forces 13 101 11 [1,2,0,7,10,8,9,6,0,5,0,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step105856 : Forces 13 101 11 [1,2,0,7,0,8,9,6,10,5,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step105857 : Forces 13 101 11 [1,2,0,7,0,8,9,6,0,5,10,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step54759 : Forces 13 101 10 [1,2,0,7,0,8,9,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step105853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105854⟩, True.intro⟩, step105855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105856⟩, True.intro⟩, step105857⟩, True.intro⟩
  decide +kernel

theorem step54760 : Forces 13 101 10 [1,2,0,7,0,8,0,6,9,5,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step105858 : Forces 13 101 11 [1,2,0,7,0,8,0,6,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105859 : Forces 13 101 11 [1,2,10,7,0,8,0,6,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step105860 : Forces 13 101 11 [1,2,0,7,10,8,0,6,0,5,9,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step105861 : Forces 13 101 11 [1,2,0,7,0,8,10,6,0,5,9,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step105862 : Forces 13 101 11 [1,2,0,7,0,8,0,6,10,5,9,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54761 : Forces 13 101 10 [1,2,0,7,0,8,0,6,0,5,9,4] [] Required := by
  refine splitGap ?_ step105858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105859⟩, True.intro⟩, step105860⟩, True.intro⟩, step105861⟩, True.intro⟩, step105862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24394 : Forces 13 101 9 [1,2,0,7,0,8,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step54756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54757⟩, True.intro⟩, step54758⟩, True.intro⟩, step54759⟩, True.intro⟩, step54760⟩, True.intro⟩, step54761⟩, True.intro⟩
  decide +kernel

theorem step54762 : Forces 13 101 10 [1,2,0,7,0,0,8,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step54763 : Forces 13 101 10 [1,2,9,7,0,0,8,6,0,5,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step54764 : Forces 13 101 10 [1,2,0,7,9,0,8,6,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105863 : Forces 13 101 11 [1,2,0,7,0,9,8,6,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105864 : Forces 13 101 11 [1,2,10,7,0,9,8,6,0,5,0,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step105865 : Forces 13 101 11 [1,2,0,7,10,9,8,6,0,5,0,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step105866 : Forces 13 101 11 [1,2,0,7,0,9,8,6,10,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step105867 : Forces 13 101 11 [1,2,0,7,0,9,8,6,0,5,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step54765 : Forces 13 101 10 [1,2,0,7,0,9,8,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step105863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105864⟩, True.intro⟩, step105865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105866⟩, True.intro⟩, step105867⟩, True.intro⟩
  decide +kernel

theorem step54766 : Forces 13 101 10 [1,2,0,7,0,0,8,6,9,5,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step54767 : Forces 13 101 10 [1,2,0,7,0,0,8,6,0,5,9,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step24395 : Forces 13 101 9 [1,2,0,7,0,0,8,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step54762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54763⟩, True.intro⟩, step54764⟩, step54765⟩, True.intro⟩, True.intro⟩, step54766⟩, True.intro⟩, step54767⟩, True.intro⟩
  decide +kernel

theorem step24396 : Forces 13 101 9 [1,2,0,7,0,0,0,6,8,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step54768 : Forces 13 101 10 [1,2,0,7,0,0,0,6,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step54769 : Forces 13 101 10 [1,2,9,7,0,0,0,6,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105868 : Forces 13 101 11 [1,2,0,7,9,0,0,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step105869 : Forces 13 101 11 [1,2,10,7,9,0,0,6,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step171103 : Forces 13 101 12 [1,2,0,7,9,10,0,6,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171104 : Forces 13 101 12 [1,2,11,7,9,10,0,6,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171105 : Forces 13 101 12 [1,2,0,7,9,10,11,6,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step171106 : Forces 13 101 12 [1,2,0,7,9,10,0,6,11,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step105870 : Forces 13 101 11 [1,2,0,7,9,10,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step171103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171105⟩, True.intro⟩, step171106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105871 : Forces 13 101 11 [1,2,0,7,9,0,10,6,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step105872 : Forces 13 101 11 [1,2,0,7,9,0,0,6,10,5,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step54770 : Forces 13 101 10 [1,2,0,7,9,0,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step105868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105869⟩, True.intro⟩, True.intro⟩, step105870⟩, step105871⟩, True.intro⟩, step105872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105873 : Forces 13 101 11 [1,2,0,7,0,9,0,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105874 : Forces 13 101 11 [1,2,10,7,0,9,0,6,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105875 : Forces 13 101 11 [1,2,0,7,10,9,0,6,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step171107 : Forces 13 101 12 [1,2,0,7,0,9,10,6,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step171108 : Forces 13 101 12 [1,2,11,7,0,9,10,6,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step404932 : Forces 13 101 15 [1,2,0,7,11,9,10,6,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404933 : Forces 13 101 15 [1,2,14,7,11,9,10,6,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404934 : Forces 13 101 15 [1,2,0,7,11,9,10,6,14,5,8,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step351217 : Forces 13 101 14 [1,2,0,7,11,9,10,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step404932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258660 : Forces 13 101 13 [1,2,0,7,11,9,10,6,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step351217
  decide +kernel

theorem step171109 : Forces 13 101 12 [1,2,0,7,11,9,10,6,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step258660
  decide +kernel

theorem step171110 : Forces 13 101 12 [1,2,0,7,0,9,10,6,11,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step105876 : Forces 13 101 11 [1,2,0,7,0,9,10,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step171107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171108⟩, True.intro⟩, step171109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105877 : Forces 13 101 11 [1,2,0,7,0,9,0,6,10,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54771 : Forces 13 101 10 [1,2,0,7,0,9,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step105873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105874⟩, True.intro⟩, step105875⟩, True.intro⟩, step105876⟩, True.intro⟩, step105877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105878 : Forces 13 101 11 [1,2,0,7,0,0,9,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step105879 : Forces 13 101 11 [1,2,10,7,0,0,9,6,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105880 : Forces 13 101 11 [1,2,0,7,10,0,9,6,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step171111 : Forces 13 101 12 [1,2,0,7,0,10,9,6,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step171112 : Forces 13 101 12 [1,2,11,7,0,10,9,6,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step404935 : Forces 13 101 15 [1,2,0,7,11,10,9,6,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404936 : Forces 13 101 15 [1,2,14,7,11,10,9,6,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404937 : Forces 13 101 15 [1,2,0,7,11,10,9,6,14,5,8,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step351218 : Forces 13 101 14 [1,2,0,7,11,10,9,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step404935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258661 : Forces 13 101 13 [1,2,0,7,11,10,9,6,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step351218
  decide +kernel

theorem step171113 : Forces 13 101 12 [1,2,0,7,11,10,9,6,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step258661
  decide +kernel

theorem step171114 : Forces 13 101 12 [1,2,0,7,0,10,9,6,11,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step105881 : Forces 13 101 11 [1,2,0,7,0,10,9,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step171111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171112⟩, True.intro⟩, step171113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105882 : Forces 13 101 11 [1,2,0,7,0,0,9,6,10,5,8,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step54772 : Forces 13 101 10 [1,2,0,7,0,0,9,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step105878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105879⟩, True.intro⟩, step105880⟩, step105881⟩, True.intro⟩, True.intro⟩, step105882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54773 : Forces 13 101 10 [1,2,0,7,0,0,0,6,9,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step24397 : Forces 13 101 9 [1,2,0,7,0,0,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step54768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54769⟩, True.intro⟩, step54770⟩, step54771⟩, step54772⟩, True.intro⟩, step54773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11023 : Forces 13 101 8 [1,2,0,7,0,0,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step24391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24392⟩, True.intro⟩, step24393⟩, step24394⟩, step24395⟩, True.intro⟩, step24396⟩, True.intro⟩, step24397⟩, True.intro⟩
  decide +kernel

end Pure13L101
