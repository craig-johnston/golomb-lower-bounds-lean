import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37712 : Forces 13 101 9 [1,4,0,6,0,0,3,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step37713 : Forces 13 101 9 [1,4,8,6,0,0,3,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step79310 : Forces 13 101 10 [1,4,0,6,8,0,3,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79311 : Forces 13 101 10 [1,4,9,6,8,0,3,0,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step139683 : Forces 13 101 11 [1,4,0,6,8,9,3,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step139684 : Forces 13 101 11 [1,4,10,6,8,9,3,0,0,7,0,2] [] Required := by
  refine collision 1 4 4 7 20 ?_
  decide +kernel

theorem step139685 : Forces 13 101 11 [1,4,0,6,8,9,3,10,0,7,0,2] [] Required := by
  refine priced 10001 [(526,p 0x64c5a8c94940a49c4a4c2c418820c2),(527,p 0x3262d464a4a04a4e24418820c2),(526,p 0x19316a2a4a5024418820c2)] ?_
  decide +kernel

theorem step139686 : Forces 13 101 11 [1,4,0,6,8,9,3,0,10,7,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step139687 : Forces 13 101 11 [1,4,0,6,8,9,3,0,0,7,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step79312 : Forces 13 101 10 [1,4,0,6,8,9,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step139683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139685⟩, step139686⟩, True.intro⟩, step139687⟩, True.intro⟩
  decide +kernel

theorem step79313 : Forces 13 101 10 [1,4,0,6,8,0,3,9,0,7,0,2] [] Required := by
  refine priced 10000 [(139,p 0x3262d464c4a0624e4c831441882c518828c2),(139,p 0x3262d464c4a05a4e44831441882c518828c2),(694,p 0x3262d464a4a0524e44831441882c518828c2),(139,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step79314 : Forces 13 101 10 [1,4,0,6,8,0,3,0,9,7,0,2] [] Required := by
  refine priced 7 [(1,p 0x3262d431692a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step139688 : Forces 13 101 11 [1,4,0,6,8,0,3,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139689 : Forces 13 101 11 [1,4,10,6,8,0,3,0,0,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step139690 : Forces 13 101 11 [1,4,0,6,8,10,3,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step309902 : Forces 13 101 13 [1,4,0,6,8,0,3,10,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step309903 : Forces 13 101 13 [1,4,12,6,8,0,3,10,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step450027 : Forces 13 101 18 [1,4,0,6,8,12,3,10,0,7,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450028 : Forces 13 101 18 [1,4,17,6,8,12,3,10,0,7,9,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step450029 : Forces 13 101 18 [1,4,0,6,8,12,3,10,17,7,9,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step447296 : Forces 13 101 17 [1,4,0,6,8,12,3,10,0,7,9,2] [] Required := by
  refine splitGap ?_ step450027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439575 : Forces 13 101 16 [1,4,0,6,8,12,3,10,0,7,9,2] [] Required := by
  refine advance 9 11 ?_ step447296
  decide +kernel

theorem step420780 : Forces 13 101 15 [1,4,0,6,8,12,3,10,0,7,9,2] [] Required := by
  refine advance 5 7 ?_ step439575
  decide +kernel

theorem step381572 : Forces 13 101 14 [1,4,0,6,8,12,3,10,0,7,9,2] [] Required := by
  refine advance 3 5 ?_ step420780
  decide +kernel

theorem step309904 : Forces 13 101 13 [1,4,0,6,8,12,3,10,0,7,9,2] [] Required := by
  refine advance 6 8 ?_ step381572
  decide +kernel

theorem step309905 : Forces 13 101 13 [1,4,0,6,8,0,3,10,12,7,9,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314398834518828c2),(527,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step216979 : Forces 13 101 12 [1,4,0,6,8,0,3,10,0,7,9,2] [] Required := by
  refine splitGap ?_ step309902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309903⟩, True.intro⟩, True.intro⟩, step309904⟩, True.intro⟩, True.intro⟩, step309905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139691 : Forces 13 101 11 [1,4,0,6,8,0,3,10,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step216979
  decide +kernel

theorem step309906 : Forces 13 101 13 [1,4,0,6,8,0,3,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step309907 : Forces 13 101 13 [1,4,12,6,8,0,3,0,10,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step309908 : Forces 13 101 13 [1,4,0,6,8,12,3,0,10,7,9,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step309909 : Forces 13 101 13 [1,4,0,6,8,0,3,12,10,7,9,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314398834518828c2),(527,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step216980 : Forces 13 101 12 [1,4,0,6,8,0,3,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step309906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309907⟩, True.intro⟩, True.intro⟩, step309908⟩, True.intro⟩, step309909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139692 : Forces 13 101 11 [1,4,0,6,8,0,3,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step216980
  decide +kernel

theorem step79315 : Forces 13 101 10 [1,4,0,6,8,0,3,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step139688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139689⟩, True.intro⟩, True.intro⟩, step139690⟩, True.intro⟩, step139691⟩, step139692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37714 : Forces 13 101 9 [1,4,0,6,8,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step79310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79311⟩, True.intro⟩, True.intro⟩, step79312⟩, True.intro⟩, step79313⟩, step79314⟩, True.intro⟩, step79315⟩, True.intro⟩
  decide +kernel

theorem step79316 : Forces 13 101 10 [1,4,0,6,0,8,3,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step79317 : Forces 13 101 10 [1,4,9,6,0,8,3,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step139693 : Forces 13 101 11 [1,4,0,6,9,8,3,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step139694 : Forces 13 101 11 [1,4,10,6,9,8,3,0,0,7,0,2] [] Required := by
  refine collision 1 4 4 7 20 ?_
  decide +kernel

theorem step139695 : Forces 13 101 11 [1,4,0,6,9,8,3,10,0,7,0,2] [] Required := by
  refine priced 9998 [(833,p 0x64c5a8c94940a49c4a4c24418820c2),(1250,p 0x64c5a8525224318818c2)] ?_
  decide +kernel

theorem step139696 : Forces 13 101 11 [1,4,0,6,9,8,3,0,10,7,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step139697 : Forces 13 101 11 [1,4,0,6,9,8,3,0,0,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step79318 : Forces 13 101 10 [1,4,0,6,9,8,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step139693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139695⟩, step139696⟩, True.intro⟩, step139697⟩, True.intro⟩
  decide +kernel

theorem step139698 : Forces 13 101 11 [1,4,0,6,0,8,3,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step139699 : Forces 13 101 11 [1,4,10,6,0,8,3,9,0,7,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step139700 : Forces 13 101 11 [1,4,0,6,10,8,3,9,0,7,0,2] [] Required := by
  refine priced 10001 [(526,p 0x64c5a8c94940a49c4a4c2c418820c2),(527,p 0x3262d464a4a04a4e24418820c2),(526,p 0x19316a2a4a5024418820c2)] ?_
  decide +kernel

theorem step139701 : Forces 13 101 11 [1,4,0,6,0,8,3,9,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step139702 : Forces 13 101 11 [1,4,0,6,0,8,3,9,0,7,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step79319 : Forces 13 101 10 [1,4,0,6,0,8,3,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step139698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139699⟩, True.intro⟩, step139700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139701⟩, True.intro⟩, step139702⟩, True.intro⟩
  decide +kernel

theorem step79320 : Forces 13 101 10 [1,4,0,6,0,8,3,0,9,7,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step79321 : Forces 13 101 10 [1,4,0,6,0,8,3,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37715 : Forces 13 101 9 [1,4,0,6,0,8,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step79316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79317⟩, True.intro⟩, step79318⟩, True.intro⟩, True.intro⟩, step79319⟩, step79320⟩, True.intro⟩, step79321⟩, True.intro⟩
  decide +kernel

theorem step79322 : Forces 13 101 10 [1,4,0,6,0,0,3,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step79323 : Forces 13 101 10 [1,4,9,6,0,0,3,8,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step139703 : Forces 13 101 11 [1,4,0,6,9,0,3,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139704 : Forces 13 101 11 [1,4,10,6,9,0,3,8,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step139705 : Forces 13 101 11 [1,4,0,6,9,10,3,8,0,7,0,2] [] Required := by
  refine priced 34 [(1,p 0xc98b519312818938c4984a4a44718838c2),(1,p 0x64c5a8c94940a49c4a4c24418820c2),(2,p 0x3262d45494a04a4e24418820c2)] ?_
  decide +kernel

theorem step139706 : Forces 13 101 11 [1,4,0,6,9,0,3,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step381573 : Forces 13 101 14 [1,4,0,6,9,0,3,8,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step381574 : Forces 13 101 14 [1,4,13,6,9,0,3,8,0,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step381575 : Forces 13 101 14 [1,4,0,6,9,13,3,8,0,7,10,2] [] Required := by
  refine priced 10000 [(278,p 0xc98940b49c4a4c2c518828c2),(833,p 0x64a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step381576 : Forces 13 101 14 [1,4,0,6,9,0,3,8,13,7,10,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step309910 : Forces 13 101 13 [1,4,0,6,9,0,3,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step381573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381574⟩, True.intro⟩, True.intro⟩, step381575⟩, True.intro⟩, True.intro⟩, step381576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216981 : Forces 13 101 12 [1,4,0,6,9,0,3,8,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step309910
  decide +kernel

theorem step139707 : Forces 13 101 11 [1,4,0,6,9,0,3,8,0,7,10,2] [] Required := by
  refine advance 6 8 ?_ step216981
  decide +kernel

theorem step79324 : Forces 13 101 10 [1,4,0,6,9,0,3,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step139703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139704⟩, True.intro⟩, True.intro⟩, step139705⟩, True.intro⟩, True.intro⟩, step139706⟩, True.intro⟩, step139707⟩, True.intro⟩
  decide +kernel

theorem step139708 : Forces 13 101 11 [1,4,0,6,0,9,3,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step139709 : Forces 13 101 11 [1,4,10,6,0,9,3,8,0,7,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step139710 : Forces 13 101 11 [1,4,0,6,10,9,3,8,0,7,0,2] [] Required := by
  refine priced 10001 [(526,p 0x64c5a8c94940a49c4a4c2c418820c2),(527,p 0x3262d464a4a04a4e24418820c2),(526,p 0x19316a2a4a5024418820c2)] ?_
  decide +kernel

theorem step139711 : Forces 13 101 11 [1,4,0,6,0,9,3,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step139712 : Forces 13 101 11 [1,4,0,6,0,9,3,8,0,7,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step79325 : Forces 13 101 10 [1,4,0,6,0,9,3,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step139708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139709⟩, True.intro⟩, step139710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139711⟩, True.intro⟩, step139712⟩, True.intro⟩
  decide +kernel

theorem step79326 : Forces 13 101 10 [1,4,0,6,0,0,3,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step79327 : Forces 13 101 10 [1,4,0,6,0,0,3,8,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step37716 : Forces 13 101 9 [1,4,0,6,0,0,3,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step79322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79323⟩, True.intro⟩, step79324⟩, step79325⟩, True.intro⟩, True.intro⟩, step79326⟩, True.intro⟩, step79327⟩, True.intro⟩
  decide +kernel

theorem step37717 : Forces 13 101 9 [1,4,0,6,0,0,3,0,8,7,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step79328 : Forces 13 101 10 [1,4,0,6,0,0,3,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step79329 : Forces 13 101 10 [1,4,9,6,0,0,3,0,0,7,8,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step79330 : Forces 13 101 10 [1,4,0,6,9,0,3,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step216982 : Forces 13 101 12 [1,4,0,6,0,9,3,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step216983 : Forces 13 101 12 [1,4,11,6,0,9,3,0,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step216984 : Forces 13 101 12 [1,4,0,6,11,9,3,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step381577 : Forces 13 101 14 [1,4,0,6,0,9,3,11,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step381578 : Forces 13 101 14 [1,4,13,6,0,9,3,11,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step447297 : Forces 13 101 17 [1,4,0,6,13,9,3,11,0,7,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447298 : Forces 13 101 17 [1,4,16,6,13,9,3,11,0,7,8,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step447299 : Forces 13 101 17 [1,4,0,6,13,9,3,11,16,7,8,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step439576 : Forces 13 101 16 [1,4,0,6,13,9,3,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step447297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420781 : Forces 13 101 15 [1,4,0,6,13,9,3,11,0,7,8,2] [] Required := by
  refine advance 9 11 ?_ step439576
  decide +kernel

theorem step381579 : Forces 13 101 14 [1,4,0,6,13,9,3,11,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step420781
  decide +kernel

theorem step381580 : Forces 13 101 14 [1,4,0,6,0,9,3,11,13,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step309911 : Forces 13 101 13 [1,4,0,6,0,9,3,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step381577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381578⟩, True.intro⟩, step381579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216985 : Forces 13 101 12 [1,4,0,6,0,9,3,11,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step309911
  decide +kernel

theorem step381581 : Forces 13 101 14 [1,4,0,6,0,9,3,0,11,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381582 : Forces 13 101 14 [1,4,13,6,0,9,3,0,11,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step381583 : Forces 13 101 14 [1,4,0,6,13,9,3,0,11,7,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step381584 : Forces 13 101 14 [1,4,0,6,0,9,3,13,11,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step309912 : Forces 13 101 13 [1,4,0,6,0,9,3,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step381581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381582⟩, True.intro⟩, step381583⟩, True.intro⟩, True.intro⟩, step381584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216986 : Forces 13 101 12 [1,4,0,6,0,9,3,0,11,7,8,2] [] Required := by
  refine advance 5 7 ?_ step309912
  decide +kernel

theorem step139713 : Forces 13 101 11 [1,4,0,6,0,9,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step216982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216983⟩, True.intro⟩, step216984⟩, True.intro⟩, True.intro⟩, step216985⟩, step216986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79331 : Forces 13 101 10 [1,4,0,6,0,9,3,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step139713
  decide +kernel

theorem step216987 : Forces 13 101 12 [1,4,0,6,0,0,3,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step216988 : Forces 13 101 12 [1,4,11,6,0,0,3,9,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step216989 : Forces 13 101 12 [1,4,0,6,11,0,3,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step381585 : Forces 13 101 14 [1,4,0,6,0,11,3,9,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step381586 : Forces 13 101 14 [1,4,13,6,0,11,3,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step447300 : Forces 13 101 17 [1,4,0,6,13,11,3,9,0,7,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447301 : Forces 13 101 17 [1,4,16,6,13,11,3,9,0,7,8,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step447302 : Forces 13 101 17 [1,4,0,6,13,11,3,9,16,7,8,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step439577 : Forces 13 101 16 [1,4,0,6,13,11,3,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step447300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420782 : Forces 13 101 15 [1,4,0,6,13,11,3,9,0,7,8,2] [] Required := by
  refine advance 9 11 ?_ step439577
  decide +kernel

theorem step381587 : Forces 13 101 14 [1,4,0,6,13,11,3,9,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step420782
  decide +kernel

theorem step381588 : Forces 13 101 14 [1,4,0,6,0,11,3,9,13,7,8,2] [] Required := by
  refine priced 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step309913 : Forces 13 101 13 [1,4,0,6,0,11,3,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step381585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381586⟩, True.intro⟩, step381587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216990 : Forces 13 101 12 [1,4,0,6,0,11,3,9,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step309913
  decide +kernel

theorem step216991 : Forces 13 101 12 [1,4,0,6,0,0,3,9,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step139714 : Forces 13 101 11 [1,4,0,6,0,0,3,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step216987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216988⟩, True.intro⟩, step216989⟩, step216990⟩, True.intro⟩, True.intro⟩, step216991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79332 : Forces 13 101 10 [1,4,0,6,0,0,3,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step139714
  decide +kernel

theorem step216992 : Forces 13 101 12 [1,4,0,6,0,0,3,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step216993 : Forces 13 101 12 [1,4,11,6,0,0,3,0,9,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step216994 : Forces 13 101 12 [1,4,0,6,11,0,3,0,9,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step309914 : Forces 13 101 13 [1,4,0,6,0,11,3,0,9,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step309915 : Forces 13 101 13 [1,4,12,6,0,11,3,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step309916 : Forces 13 101 13 [1,4,0,6,12,11,3,0,9,7,8,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step309917 : Forces 13 101 13 [1,4,0,6,0,11,3,12,9,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step216995 : Forces 13 101 12 [1,4,0,6,0,11,3,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step309914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309915⟩, True.intro⟩, step309916⟩, True.intro⟩, True.intro⟩, step309917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216996 : Forces 13 101 12 [1,4,0,6,0,0,3,11,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step139715 : Forces 13 101 11 [1,4,0,6,0,0,3,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step216992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216993⟩, True.intro⟩, step216994⟩, step216995⟩, True.intro⟩, step216996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79333 : Forces 13 101 10 [1,4,0,6,0,0,3,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step139715
  decide +kernel

theorem step37718 : Forces 13 101 9 [1,4,0,6,0,0,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step79328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79329⟩, True.intro⟩, step79330⟩, step79331⟩, True.intro⟩, step79332⟩, step79333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16920 : Forces 13 101 8 [1,4,0,6,0,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step37712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37713⟩, True.intro⟩, step37714⟩, step37715⟩, True.intro⟩, step37716⟩, step37717⟩, True.intro⟩, step37718⟩, True.intro⟩
  decide +kernel

theorem step37719 : Forces 13 101 9 [1,4,0,6,0,0,3,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step37720 : Forces 13 101 9 [1,4,8,6,0,0,3,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step139716 : Forces 13 101 11 [1,4,0,6,8,0,3,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139717 : Forces 13 101 11 [1,4,10,6,8,0,3,0,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step216997 : Forces 13 101 12 [1,4,0,6,8,10,3,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step216998 : Forces 13 101 12 [1,4,11,6,8,10,3,0,0,0,7,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step216999 : Forces 13 101 12 [1,4,0,6,8,10,3,11,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step309918 : Forces 13 101 13 [1,4,0,6,8,10,3,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step309919 : Forces 13 101 13 [1,4,12,6,8,10,3,0,11,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step309920 : Forces 13 101 13 [1,4,0,6,8,10,3,12,11,0,7,2] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c528c3c718838c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step309921 : Forces 13 101 13 [1,4,0,6,8,10,3,0,11,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step217000 : Forces 13 101 12 [1,4,0,6,8,10,3,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step309918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309920⟩, True.intro⟩, step309921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217001 : Forces 13 101 12 [1,4,0,6,8,10,3,0,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step139718 : Forces 13 101 11 [1,4,0,6,8,10,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step216997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216999⟩, step217000⟩, step217001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217002 : Forces 13 101 12 [1,4,0,6,8,0,3,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step217003 : Forces 13 101 12 [1,4,11,6,8,0,3,10,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step217004 : Forces 13 101 12 [1,4,0,6,8,11,3,10,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step309922 : Forces 13 101 13 [1,4,0,6,8,0,3,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step309923 : Forces 13 101 13 [1,4,12,6,8,0,3,10,11,0,7,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48a520528e4483143988)] ?_
  decide +kernel

theorem step309924 : Forces 13 101 13 [1,4,0,6,8,12,3,10,11,0,7,2] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c528c3c718838c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step309925 : Forces 13 101 13 [1,4,0,6,8,0,3,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step217005 : Forces 13 101 12 [1,4,0,6,8,0,3,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step309922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309923⟩, True.intro⟩, True.intro⟩, step309924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309926 : Forces 13 101 13 [1,4,0,6,8,0,3,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step309927 : Forces 13 101 13 [1,4,12,6,8,0,3,10,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step309928 : Forces 13 101 13 [1,4,0,6,8,12,3,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step439578 : Forces 13 101 16 [1,4,0,6,8,0,3,10,12,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step439579 : Forces 13 101 16 [1,4,15,6,8,0,3,10,12,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step439580 : Forces 13 101 16 [1,4,0,6,8,15,3,10,12,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step420783 : Forces 13 101 15 [1,4,0,6,8,0,3,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step439578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439579⟩, True.intro⟩, True.intro⟩, step439580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381589 : Forces 13 101 14 [1,4,0,6,8,0,3,10,12,11,7,2] [] Required := by
  refine advance 3 5 ?_ step420783
  decide +kernel

theorem step309929 : Forces 13 101 13 [1,4,0,6,8,0,3,10,12,11,7,2] [] Required := by
  refine advance 6 8 ?_ step381589
  decide +kernel

theorem step217006 : Forces 13 101 12 [1,4,0,6,8,0,3,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step309926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309927⟩, True.intro⟩, True.intro⟩, step309928⟩, True.intro⟩, True.intro⟩, step309929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139719 : Forces 13 101 11 [1,4,0,6,8,0,3,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step217002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217003⟩, True.intro⟩, True.intro⟩, step217004⟩, True.intro⟩, True.intro⟩, step217005⟩, step217006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217007 : Forces 13 101 12 [1,4,0,6,8,0,3,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217008 : Forces 13 101 12 [1,4,11,6,8,0,3,0,10,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x32629254941c89062873103186),(1053,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step217009 : Forces 13 101 12 [1,4,0,6,8,11,3,0,10,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step217010 : Forces 13 101 12 [1,4,0,6,8,0,3,11,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step309930 : Forces 13 101 13 [1,4,0,6,8,0,3,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step309931 : Forces 13 101 13 [1,4,12,6,8,0,3,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step309932 : Forces 13 101 13 [1,4,0,6,8,12,3,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step381590 : Forces 13 101 14 [1,4,0,6,8,0,3,12,10,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step381591 : Forces 13 101 14 [1,4,13,6,8,0,3,12,10,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step381592 : Forces 13 101 14 [1,4,0,6,8,13,3,12,10,11,7,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step309933 : Forces 13 101 13 [1,4,0,6,8,0,3,12,10,11,7,2] [] Required := by
  refine splitGap ?_ step381590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381591⟩, True.intro⟩, True.intro⟩, step381592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217011 : Forces 13 101 12 [1,4,0,6,8,0,3,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step309930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309931⟩, True.intro⟩, True.intro⟩, step309932⟩, True.intro⟩, step309933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139720 : Forces 13 101 11 [1,4,0,6,8,0,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step217007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217008⟩, True.intro⟩, True.intro⟩, step217009⟩, True.intro⟩, step217010⟩, True.intro⟩, step217011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217012 : Forces 13 101 12 [1,4,0,6,8,0,3,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217013 : Forces 13 101 12 [1,4,11,6,8,0,3,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step217014 : Forces 13 101 12 [1,4,0,6,8,11,3,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step217015 : Forces 13 101 12 [1,4,0,6,8,0,3,11,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step309934 : Forces 13 101 13 [1,4,0,6,8,0,3,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step309935 : Forces 13 101 13 [1,4,12,6,8,0,3,0,11,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step381593 : Forces 13 101 14 [1,4,0,6,8,12,3,0,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step381594 : Forces 13 101 14 [1,4,13,6,8,12,3,0,11,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step381595 : Forces 13 101 14 [1,4,0,6,8,12,3,13,11,10,7,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step309936 : Forces 13 101 13 [1,4,0,6,8,12,3,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step381593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381596 : Forces 13 101 14 [1,4,0,6,8,0,3,12,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step381597 : Forces 13 101 14 [1,4,13,6,8,0,3,12,11,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step381598 : Forces 13 101 14 [1,4,0,6,8,13,3,12,11,10,7,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step309937 : Forces 13 101 13 [1,4,0,6,8,0,3,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step381596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381597⟩, True.intro⟩, True.intro⟩, step381598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217016 : Forces 13 101 12 [1,4,0,6,8,0,3,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step309934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309935⟩, True.intro⟩, True.intro⟩, step309936⟩, True.intro⟩, step309937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139721 : Forces 13 101 11 [1,4,0,6,8,0,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step217012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217013⟩, True.intro⟩, True.intro⟩, step217014⟩, True.intro⟩, step217015⟩, step217016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79334 : Forces 13 101 10 [1,4,0,6,8,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step139716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139717⟩, True.intro⟩, True.intro⟩, step139718⟩, True.intro⟩, step139719⟩, step139720⟩, step139721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37721 : Forces 13 101 9 [1,4,0,6,8,0,3,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79334
  decide +kernel

theorem step139722 : Forces 13 101 11 [1,4,0,6,0,8,3,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step139723 : Forces 13 101 11 [1,4,10,6,0,8,3,0,0,0,7,2] [] Required := by
  refine priced 9999 [(417,p 0x32ca64a0e25061e3148),(416,p 0x32ca64a0e21061e3148),(417,p 0x32aa64a0e21061e3148),(417,p 0x32aa6420e21061e3148),(416,p 0x32aa6420e21061e2948)] ?_
  decide +kernel

theorem step309938 : Forces 13 101 13 [1,4,0,6,10,8,3,0,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step309939 : Forces 13 101 13 [1,4,12,6,10,8,3,0,0,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step381599 : Forces 13 101 14 [1,4,0,6,10,8,3,12,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step381600 : Forces 13 101 14 [1,4,13,6,10,8,3,12,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step381601 : Forces 13 101 14 [1,4,0,6,10,8,3,12,13,0,7,2] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step420784 : Forces 13 101 15 [1,4,0,6,10,8,3,12,0,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step420785 : Forces 13 101 15 [1,4,14,6,10,8,3,12,0,13,7,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step420786 : Forces 13 101 15 [1,4,0,6,10,8,3,12,14,13,7,2] [] Required := by
  refine collision 3 7 8 10 27 ?_
  decide +kernel

theorem step381602 : Forces 13 101 14 [1,4,0,6,10,8,3,12,0,13,7,2] [] Required := by
  refine splitGap ?_ step420784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309940 : Forces 13 101 13 [1,4,0,6,10,8,3,12,0,0,7,2] [] Required := by
  refine splitGap ?_ step381599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381601⟩, step381602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381603 : Forces 13 101 14 [1,4,0,6,10,8,3,0,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381604 : Forces 13 101 14 [1,4,13,6,10,8,3,0,12,0,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step381605 : Forces 13 101 14 [1,4,0,6,10,8,3,13,12,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step420787 : Forces 13 101 15 [1,4,0,6,10,8,3,0,12,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step420788 : Forces 13 101 15 [1,4,14,6,10,8,3,0,12,13,7,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step420789 : Forces 13 101 15 [1,4,0,6,10,8,3,14,12,13,7,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step381606 : Forces 13 101 14 [1,4,0,6,10,8,3,0,12,13,7,2] [] Required := by
  refine splitGap ?_ step420787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309941 : Forces 13 101 13 [1,4,0,6,10,8,3,0,12,0,7,2] [] Required := by
  refine splitGap ?_ step381603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381605⟩, True.intro⟩, step381606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309942 : Forces 13 101 13 [1,4,0,6,10,8,3,0,0,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step217017 : Forces 13 101 12 [1,4,0,6,10,8,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step309938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309940⟩, step309941⟩, step309942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139724 : Forces 13 101 11 [1,4,0,6,10,8,3,0,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step217017
  decide +kernel

theorem step309943 : Forces 13 101 13 [1,4,0,6,0,8,3,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step309944 : Forces 13 101 13 [1,4,12,6,0,8,3,10,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x65525281e2948)] ?_
  decide +kernel

theorem step309945 : Forces 13 101 13 [1,4,0,6,12,8,3,10,0,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x195494a04a4e24418820c2),(3333,p 0x2a4a52)] ?_
  decide +kernel

theorem step420790 : Forces 13 101 15 [1,4,0,6,0,8,3,10,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step420791 : Forces 13 101 15 [1,4,14,6,0,8,3,10,12,0,7,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step420792 : Forces 13 101 15 [1,4,0,6,14,8,3,10,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step420793 : Forces 13 101 15 [1,4,0,6,0,8,3,10,12,14,7,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step381607 : Forces 13 101 14 [1,4,0,6,0,8,3,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step420790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420791⟩, True.intro⟩, step420792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309946 : Forces 13 101 13 [1,4,0,6,0,8,3,10,12,0,7,2] [] Required := by
  refine advance 6 8 ?_ step381607
  decide +kernel

theorem step309947 : Forces 13 101 13 [1,4,0,6,0,8,3,10,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step217018 : Forces 13 101 12 [1,4,0,6,0,8,3,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step309943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309944⟩, True.intro⟩, step309945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309946⟩, step309947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139725 : Forces 13 101 11 [1,4,0,6,0,8,3,10,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step217018
  decide +kernel

theorem step309948 : Forces 13 101 13 [1,4,0,6,0,8,3,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step381608 : Forces 13 101 14 [1,4,12,6,0,8,3,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step381609 : Forces 13 101 14 [1,4,12,6,13,8,3,0,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x3252924c841c420c)] ?_
  decide +kernel

theorem step381610 : Forces 13 101 14 [1,4,12,6,0,8,3,13,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step381611 : Forces 13 101 14 [1,4,12,6,0,8,3,0,10,13,7,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step309949 : Forces 13 101 13 [1,4,12,6,0,8,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step381608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381609⟩, True.intro⟩, True.intro⟩, step381610⟩, True.intro⟩, step381611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381612 : Forces 13 101 14 [1,4,0,6,12,8,3,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381613 : Forces 13 101 14 [1,4,13,6,12,8,3,0,10,0,7,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step381614 : Forces 13 101 14 [1,4,0,6,12,8,3,13,10,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step381615 : Forces 13 101 14 [1,4,0,6,12,8,3,0,10,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step309950 : Forces 13 101 13 [1,4,0,6,12,8,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step381612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381614⟩, True.intro⟩, step381615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381616 : Forces 13 101 14 [1,4,0,6,0,8,3,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381617 : Forces 13 101 14 [1,4,13,6,0,8,3,12,10,0,7,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step420794 : Forces 13 101 15 [1,4,0,6,13,8,3,12,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420795 : Forces 13 101 15 [1,4,14,6,13,8,3,12,10,0,7,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step420796 : Forces 13 101 15 [1,4,0,6,13,8,3,12,10,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step381618 : Forces 13 101 14 [1,4,0,6,13,8,3,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step420794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381619 : Forces 13 101 14 [1,4,0,6,0,8,3,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step309951 : Forces 13 101 13 [1,4,0,6,0,8,3,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step381616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381617⟩, True.intro⟩, step381618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381620 : Forces 13 101 14 [1,4,0,6,0,8,3,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381621 : Forces 13 101 14 [1,4,13,6,0,8,3,0,10,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step381622 : Forces 13 101 14 [1,4,0,6,13,8,3,0,10,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step420797 : Forces 13 101 15 [1,4,0,6,0,8,3,13,10,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420798 : Forces 13 101 15 [1,4,14,6,0,8,3,13,10,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step420799 : Forces 13 101 15 [1,4,0,6,14,8,3,13,10,12,7,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step381623 : Forces 13 101 14 [1,4,0,6,0,8,3,13,10,12,7,2] [] Required := by
  refine splitGap ?_ step420797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420798⟩, True.intro⟩, step420799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309952 : Forces 13 101 13 [1,4,0,6,0,8,3,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step381620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381621⟩, True.intro⟩, step381622⟩, True.intro⟩, True.intro⟩, step381623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217019 : Forces 13 101 12 [1,4,0,6,0,8,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step309948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309949⟩, True.intro⟩, step309950⟩, True.intro⟩, True.intro⟩, step309951⟩, True.intro⟩, step309952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139726 : Forces 13 101 11 [1,4,0,6,0,8,3,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step217019
  decide +kernel

theorem step309953 : Forces 13 101 13 [1,4,0,6,0,8,3,0,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step309954 : Forces 13 101 13 [1,4,12,6,0,8,3,0,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step381624 : Forces 13 101 14 [1,4,0,6,12,8,3,0,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step381625 : Forces 13 101 14 [1,4,13,6,12,8,3,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step420800 : Forces 13 101 15 [1,4,0,6,12,8,3,13,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step420801 : Forces 13 101 15 [1,4,14,6,12,8,3,13,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step420802 : Forces 13 101 15 [1,4,0,6,12,8,3,13,14,10,7,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step381626 : Forces 13 101 14 [1,4,0,6,12,8,3,13,0,10,7,2] [] Required := by
  refine splitGap ?_ step420800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381627 : Forces 13 101 14 [1,4,0,6,12,8,3,0,13,10,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step309955 : Forces 13 101 13 [1,4,0,6,12,8,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step381624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381626⟩, step381627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381628 : Forces 13 101 14 [1,4,0,6,0,8,3,12,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step381629 : Forces 13 101 14 [1,4,13,6,0,8,3,12,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step381630 : Forces 13 101 14 [1,4,0,6,13,8,3,12,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step381631 : Forces 13 101 14 [1,4,0,6,0,8,3,12,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step309956 : Forces 13 101 13 [1,4,0,6,0,8,3,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step381628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381629⟩, True.intro⟩, step381630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381632 : Forces 13 101 14 [1,4,0,6,0,8,3,0,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381633 : Forces 13 101 14 [1,4,13,6,0,8,3,0,12,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step381634 : Forces 13 101 14 [1,4,0,6,13,8,3,0,12,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step420803 : Forces 13 101 15 [1,4,0,6,0,8,3,13,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420804 : Forces 13 101 15 [1,4,14,6,0,8,3,13,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step420805 : Forces 13 101 15 [1,4,0,6,14,8,3,13,12,10,7,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step381635 : Forces 13 101 14 [1,4,0,6,0,8,3,13,12,10,7,2] [] Required := by
  refine splitGap ?_ step420803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420804⟩, True.intro⟩, step420805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309957 : Forces 13 101 13 [1,4,0,6,0,8,3,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step381632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381633⟩, True.intro⟩, step381634⟩, True.intro⟩, True.intro⟩, step381635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217020 : Forces 13 101 12 [1,4,0,6,0,8,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step309953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309954⟩, True.intro⟩, step309955⟩, True.intro⟩, True.intro⟩, step309956⟩, step309957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139727 : Forces 13 101 11 [1,4,0,6,0,8,3,0,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step217020
  decide +kernel

theorem step79335 : Forces 13 101 10 [1,4,0,6,0,8,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step139722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139723⟩, True.intro⟩, step139724⟩, True.intro⟩, True.intro⟩, step139725⟩, step139726⟩, step139727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37722 : Forces 13 101 9 [1,4,0,6,0,8,3,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79335
  decide +kernel

end Pure13L101
