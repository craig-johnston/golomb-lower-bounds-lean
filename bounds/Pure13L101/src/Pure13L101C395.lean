import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step111782 : Forces 13 101 11 [1,5,0,8,9,0,2,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step111783 : Forces 13 101 11 [1,5,10,8,9,0,2,0,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step179335 : Forces 13 101 12 [1,5,0,8,9,10,2,0,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step179336 : Forces 13 101 12 [1,5,11,8,9,10,2,0,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step407781 : Forces 13 101 15 [1,5,0,8,9,10,2,11,0,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step407782 : Forces 13 101 15 [1,5,14,8,9,10,2,11,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step407783 : Forces 13 101 15 [1,5,0,8,9,10,2,11,14,0,4,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step407784 : Forces 13 101 15 [1,5,0,8,9,10,2,11,0,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step356769 : Forces 13 101 14 [1,5,0,8,9,10,2,11,0,0,4,3] [] Required := by
  refine splitGap ?_ step407781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407783⟩, step407784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267174 : Forces 13 101 13 [1,5,0,8,9,10,2,11,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step356769
  decide +kernel

theorem step179337 : Forces 13 101 12 [1,5,0,8,9,10,2,11,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267174
  decide +kernel

theorem step356770 : Forces 13 101 14 [1,5,0,8,9,10,2,0,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356771 : Forces 13 101 14 [1,5,13,8,9,10,2,0,11,0,4,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step407785 : Forces 13 101 15 [1,5,0,8,9,10,2,13,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407786 : Forces 13 101 15 [1,5,14,8,9,10,2,13,11,0,4,3] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step407787 : Forces 13 101 15 [1,5,0,8,9,10,2,13,11,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step356772 : Forces 13 101 14 [1,5,0,8,9,10,2,13,11,0,4,3] [] Required := by
  refine splitGap ?_ step407785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356773 : Forces 13 101 14 [1,5,0,8,9,10,2,0,11,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step267175 : Forces 13 101 13 [1,5,0,8,9,10,2,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step356770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356772⟩, True.intro⟩, step356773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179338 : Forces 13 101 12 [1,5,0,8,9,10,2,0,11,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267175
  decide +kernel

theorem step356774 : Forces 13 101 14 [1,5,0,8,9,10,2,0,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step356775 : Forces 13 101 14 [1,5,13,8,9,10,2,0,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step356776 : Forces 13 101 14 [1,5,0,8,9,10,2,13,0,11,4,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step407788 : Forces 13 101 15 [1,5,0,8,9,10,2,0,13,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step407789 : Forces 13 101 15 [1,5,14,8,9,10,2,0,13,11,4,3] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step407790 : Forces 13 101 15 [1,5,0,8,9,10,2,14,13,11,4,3] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step356777 : Forces 13 101 14 [1,5,0,8,9,10,2,0,13,11,4,3] [] Required := by
  refine splitGap ?_ step407788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267176 : Forces 13 101 13 [1,5,0,8,9,10,2,0,0,11,4,3] [] Required := by
  refine splitGap ?_ step356774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356776⟩, step356777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179339 : Forces 13 101 12 [1,5,0,8,9,10,2,0,0,11,4,3] [] Required := by
  refine advance 5 7 ?_ step267176
  decide +kernel

theorem step111784 : Forces 13 101 11 [1,5,0,8,9,10,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step179335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179337⟩, step179338⟩, step179339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179340 : Forces 13 101 12 [1,5,0,8,9,0,2,10,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179341 : Forces 13 101 12 [1,5,11,8,9,0,2,10,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step407791 : Forces 13 101 15 [1,5,0,8,9,11,2,10,0,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step407792 : Forces 13 101 15 [1,5,14,8,9,11,2,10,0,0,4,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step433716 : Forces 13 101 16 [1,5,0,8,9,11,2,10,14,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433717 : Forces 13 101 16 [1,5,15,8,9,11,2,10,14,0,4,3] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step433718 : Forces 13 101 16 [1,5,0,8,9,11,2,10,14,15,4,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step407793 : Forces 13 101 15 [1,5,0,8,9,11,2,10,14,0,4,3] [] Required := by
  refine splitGap ?_ step433716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433719 : Forces 13 101 16 [1,5,0,8,9,11,2,10,0,14,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433720 : Forces 13 101 16 [1,5,15,8,9,11,2,10,0,14,4,3] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step445054 : Forces 13 101 17 [1,5,0,8,9,11,2,10,15,14,4,3] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445055 : Forces 13 101 17 [1,5,16,8,9,11,2,10,15,14,4,3] [] Required := by
  refine collision 1 3 9 12 21 ?_
  decide +kernel

theorem step433721 : Forces 13 101 16 [1,5,0,8,9,11,2,10,15,14,4,3] [] Required := by
  refine splitGap ?_ step445054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407794 : Forces 13 101 15 [1,5,0,8,9,11,2,10,0,14,4,3] [] Required := by
  refine splitGap ?_ step433719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356778 : Forces 13 101 14 [1,5,0,8,9,11,2,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step407791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407793⟩, step407794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267177 : Forces 13 101 13 [1,5,0,8,9,11,2,10,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step356778
  decide +kernel

theorem step179342 : Forces 13 101 12 [1,5,0,8,9,11,2,10,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step267177
  decide +kernel

theorem step356779 : Forces 13 101 14 [1,5,0,8,9,0,2,10,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step356780 : Forces 13 101 14 [1,5,13,8,9,0,2,10,11,0,4,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step407795 : Forces 13 101 15 [1,5,0,8,9,13,2,10,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407796 : Forces 13 101 15 [1,5,14,8,9,13,2,10,11,0,4,3] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step407797 : Forces 13 101 15 [1,5,0,8,9,13,2,10,11,14,4,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step356781 : Forces 13 101 14 [1,5,0,8,9,13,2,10,11,0,4,3] [] Required := by
  refine splitGap ?_ step407795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356782 : Forces 13 101 14 [1,5,0,8,9,0,2,10,11,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step267178 : Forces 13 101 13 [1,5,0,8,9,0,2,10,11,0,4,3] [] Required := by
  refine splitGap ?_ step356779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356780⟩, True.intro⟩, True.intro⟩, step356781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179343 : Forces 13 101 12 [1,5,0,8,9,0,2,10,11,0,4,3] [] Required := by
  refine advance 6 8 ?_ step267178
  decide +kernel

theorem step356783 : Forces 13 101 14 [1,5,0,8,9,0,2,10,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356784 : Forces 13 101 14 [1,5,13,8,9,0,2,10,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step356785 : Forces 13 101 14 [1,5,0,8,9,13,2,10,0,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step356786 : Forces 13 101 14 [1,5,0,8,9,0,2,10,13,11,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step267179 : Forces 13 101 13 [1,5,0,8,9,0,2,10,0,11,4,3] [] Required := by
  refine splitGap ?_ step356783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356784⟩, True.intro⟩, True.intro⟩, step356785⟩, True.intro⟩, True.intro⟩, step356786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179344 : Forces 13 101 12 [1,5,0,8,9,0,2,10,0,11,4,3] [] Required := by
  refine advance 6 8 ?_ step267179
  decide +kernel

theorem step111785 : Forces 13 101 11 [1,5,0,8,9,0,2,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step179340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179341⟩, True.intro⟩, True.intro⟩, step179342⟩, True.intro⟩, True.intro⟩, step179343⟩, step179344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179345 : Forces 13 101 12 [1,5,0,8,9,0,2,0,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179346 : Forces 13 101 12 [1,5,11,8,9,0,2,0,10,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step267180 : Forces 13 101 13 [1,5,0,8,9,11,2,0,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step267181 : Forces 13 101 13 [1,5,12,8,9,11,2,0,10,0,4,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step267182 : Forces 13 101 13 [1,5,0,8,9,11,2,12,10,0,4,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step267183 : Forces 13 101 13 [1,5,0,8,9,11,2,0,10,12,4,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step179347 : Forces 13 101 12 [1,5,0,8,9,11,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step267180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267182⟩, True.intro⟩, step267183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267184 : Forces 13 101 13 [1,5,0,8,9,0,2,11,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step267185 : Forces 13 101 13 [1,5,12,8,9,0,2,11,10,0,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step267186 : Forces 13 101 13 [1,5,0,8,9,12,2,11,10,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step267187 : Forces 13 101 13 [1,5,0,8,9,0,2,11,10,12,4,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step179348 : Forces 13 101 12 [1,5,0,8,9,0,2,11,10,0,4,3] [] Required := by
  refine splitGap ?_ step267184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267185⟩, True.intro⟩, True.intro⟩, step267186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267188 : Forces 13 101 13 [1,5,0,8,9,0,2,0,10,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267189 : Forces 13 101 13 [1,5,12,8,9,0,2,0,10,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step267190 : Forces 13 101 13 [1,5,0,8,9,12,2,0,10,11,4,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step267191 : Forces 13 101 13 [1,5,0,8,9,0,2,12,10,11,4,3] [] Required := by
  refine priced 10000 [(430,p 0x4c831441882c518828c2),(645,p 0x44831439882c518828c2),(108,p 0x22398a1c318818c2)] ?_
  decide +kernel

theorem step179349 : Forces 13 101 12 [1,5,0,8,9,0,2,0,10,11,4,3] [] Required := by
  refine splitGap ?_ step267188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267189⟩, True.intro⟩, True.intro⟩, step267190⟩, True.intro⟩, step267191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111786 : Forces 13 101 11 [1,5,0,8,9,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step179345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179346⟩, True.intro⟩, True.intro⟩, step179347⟩, True.intro⟩, step179348⟩, True.intro⟩, step179349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111787 : Forces 13 101 11 [1,5,0,8,9,0,2,0,0,10,4,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step59410 : Forces 13 101 10 [1,5,0,8,9,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step111782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111783⟩, True.intro⟩, True.intro⟩, step111784⟩, True.intro⟩, step111785⟩, step111786⟩, step111787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111788 : Forces 13 101 11 [1,5,0,8,0,9,2,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step111789 : Forces 13 101 11 [1,5,10,8,0,9,2,0,0,0,4,3] [] Required := by
  refine priced 25 [(1,p 0x6594c941c420c3c72902946),(1,p 0x32ca64a0e21061e3148),(1,p 0x32ba64a0e21061e3148),(2,p 0x32aa64a0e21061e2948)] ?_
  decide +kernel

theorem step267192 : Forces 13 101 13 [1,5,0,8,10,9,2,0,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step267193 : Forces 13 101 13 [1,5,12,8,10,9,2,0,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step356787 : Forces 13 101 14 [1,5,0,8,10,9,2,12,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step356788 : Forces 13 101 14 [1,5,13,8,10,9,2,12,0,0,4,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step356789 : Forces 13 101 14 [1,5,0,8,10,9,2,12,13,0,4,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step433722 : Forces 13 101 16 [1,5,0,8,10,9,2,12,0,13,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433723 : Forces 13 101 16 [1,5,15,8,10,9,2,12,0,13,4,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433724 : Forces 13 101 16 [1,5,0,8,10,9,2,12,15,13,4,3] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step407798 : Forces 13 101 15 [1,5,0,8,10,9,2,12,0,13,4,3] [] Required := by
  refine splitGap ?_ step433722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356790 : Forces 13 101 14 [1,5,0,8,10,9,2,12,0,13,4,3] [] Required := by
  refine advance 6 8 ?_ step407798
  decide +kernel

theorem step267194 : Forces 13 101 13 [1,5,0,8,10,9,2,12,0,0,4,3] [] Required := by
  refine splitGap ?_ step356787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356789⟩, step356790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356791 : Forces 13 101 14 [1,5,0,8,10,9,2,0,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356792 : Forces 13 101 14 [1,5,13,8,10,9,2,0,12,0,4,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step356793 : Forces 13 101 14 [1,5,0,8,10,9,2,13,12,0,4,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step356794 : Forces 13 101 14 [1,5,0,8,10,9,2,0,12,13,4,3] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step267195 : Forces 13 101 13 [1,5,0,8,10,9,2,0,12,0,4,3] [] Required := by
  refine splitGap ?_ step356791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356793⟩, True.intro⟩, step356794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267196 : Forces 13 101 13 [1,5,0,8,10,9,2,0,0,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step179350 : Forces 13 101 12 [1,5,0,8,10,9,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step267192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267194⟩, step267195⟩, step267196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111790 : Forces 13 101 11 [1,5,0,8,10,9,2,0,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step179350
  decide +kernel

theorem step356795 : Forces 13 101 14 [1,5,0,8,0,9,2,10,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step356796 : Forces 13 101 14 [1,5,13,8,0,9,2,10,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step356797 : Forces 13 101 14 [1,5,0,8,13,9,2,10,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step407799 : Forces 13 101 15 [1,5,0,8,0,9,2,10,13,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step433725 : Forces 13 101 16 [1,5,14,8,0,9,2,10,13,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step433726 : Forces 13 101 16 [1,5,14,8,15,9,2,10,13,0,4,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step433727 : Forces 13 101 16 [1,5,14,8,0,9,2,10,13,15,4,3] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step407800 : Forces 13 101 15 [1,5,14,8,0,9,2,10,13,0,4,3] [] Required := by
  refine splitGap ?_ step433725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407801 : Forces 13 101 15 [1,5,0,8,14,9,2,10,13,0,4,3] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step407802 : Forces 13 101 15 [1,5,0,8,0,9,2,10,13,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step356798 : Forces 13 101 14 [1,5,0,8,0,9,2,10,13,0,4,3] [] Required := by
  refine splitGap ?_ step407799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407800⟩, True.intro⟩, step407801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407803 : Forces 13 101 15 [1,5,0,8,0,9,2,10,0,13,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step407804 : Forces 13 101 15 [1,5,14,8,0,9,2,10,0,13,4,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step433728 : Forces 13 101 16 [1,5,0,8,14,9,2,10,0,13,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433729 : Forces 13 101 16 [1,5,15,8,14,9,2,10,0,13,4,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433730 : Forces 13 101 16 [1,5,0,8,14,9,2,10,15,13,4,3] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step407805 : Forces 13 101 15 [1,5,0,8,14,9,2,10,0,13,4,3] [] Required := by
  refine splitGap ?_ step433728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433731 : Forces 13 101 16 [1,5,0,8,0,9,2,10,14,13,4,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433732 : Forces 13 101 16 [1,5,15,8,0,9,2,10,14,13,4,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433733 : Forces 13 101 16 [1,5,0,8,15,9,2,10,14,13,4,3] [] Required := by
  refine collision 3 7 8 12 34 ?_
  decide +kernel

theorem step407806 : Forces 13 101 15 [1,5,0,8,0,9,2,10,14,13,4,3] [] Required := by
  refine splitGap ?_ step433731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433732⟩, True.intro⟩, step433733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356799 : Forces 13 101 14 [1,5,0,8,0,9,2,10,0,13,4,3] [] Required := by
  refine splitGap ?_ step407803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407804⟩, True.intro⟩, step407805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267197 : Forces 13 101 13 [1,5,0,8,0,9,2,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step356795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356796⟩, True.intro⟩, step356797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356798⟩, step356799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179351 : Forces 13 101 12 [1,5,0,8,0,9,2,10,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step267197
  decide +kernel

theorem step111791 : Forces 13 101 11 [1,5,0,8,0,9,2,10,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step179351
  decide +kernel

theorem step267198 : Forces 13 101 13 [1,5,0,8,0,9,2,0,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step356800 : Forces 13 101 14 [1,5,12,8,0,9,2,0,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step356801 : Forces 13 101 14 [1,5,12,8,13,9,2,0,10,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step356802 : Forces 13 101 14 [1,5,12,8,0,9,2,13,10,0,4,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step356803 : Forces 13 101 14 [1,5,12,8,0,9,2,0,10,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step267199 : Forces 13 101 13 [1,5,12,8,0,9,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step356800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356801⟩, True.intro⟩, True.intro⟩, step356802⟩, True.intro⟩, step356803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356804 : Forces 13 101 14 [1,5,0,8,12,9,2,0,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356805 : Forces 13 101 14 [1,5,13,8,12,9,2,0,10,0,4,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step356806 : Forces 13 101 14 [1,5,0,8,12,9,2,13,10,0,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step356807 : Forces 13 101 14 [1,5,0,8,12,9,2,0,10,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267200 : Forces 13 101 13 [1,5,0,8,12,9,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step356804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356806⟩, True.intro⟩, step356807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356808 : Forces 13 101 14 [1,5,0,8,0,9,2,12,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step433734 : Forces 13 101 16 [1,5,13,8,0,9,2,12,10,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step433735 : Forces 13 101 16 [1,5,13,8,15,9,2,12,10,0,4,3] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step433736 : Forces 13 101 16 [1,5,13,8,0,9,2,12,10,15,4,3] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step407807 : Forces 13 101 15 [1,5,13,8,0,9,2,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step433734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356809 : Forces 13 101 14 [1,5,13,8,0,9,2,12,10,0,4,3] [] Required := by
  refine advance 6 8 ?_ step407807
  decide +kernel

theorem step356810 : Forces 13 101 14 [1,5,0,8,13,9,2,12,10,0,4,3] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step356811 : Forces 13 101 14 [1,5,0,8,0,9,2,12,10,13,4,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step267201 : Forces 13 101 13 [1,5,0,8,0,9,2,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step356808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356809⟩, True.intro⟩, step356810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356812 : Forces 13 101 14 [1,5,0,8,0,9,2,0,10,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step356813 : Forces 13 101 14 [1,5,13,8,0,9,2,0,10,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step356814 : Forces 13 101 14 [1,5,0,8,13,9,2,0,10,12,4,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step407808 : Forces 13 101 15 [1,5,0,8,0,9,2,13,10,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step407809 : Forces 13 101 15 [1,5,14,8,0,9,2,13,10,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step407810 : Forces 13 101 15 [1,5,0,8,14,9,2,13,10,12,4,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step356815 : Forces 13 101 14 [1,5,0,8,0,9,2,13,10,12,4,3] [] Required := by
  refine splitGap ?_ step407808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407809⟩, True.intro⟩, step407810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267202 : Forces 13 101 13 [1,5,0,8,0,9,2,0,10,12,4,3] [] Required := by
  refine splitGap ?_ step356812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356813⟩, True.intro⟩, step356814⟩, True.intro⟩, True.intro⟩, step356815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179352 : Forces 13 101 12 [1,5,0,8,0,9,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step267198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267199⟩, True.intro⟩, step267200⟩, True.intro⟩, True.intro⟩, step267201⟩, True.intro⟩, step267202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111792 : Forces 13 101 11 [1,5,0,8,0,9,2,0,10,0,4,3] [] Required := by
  refine advance 5 7 ?_ step179352
  decide +kernel

theorem step267203 : Forces 13 101 13 [1,5,0,8,0,9,2,0,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step267204 : Forces 13 101 13 [1,5,12,8,0,9,2,0,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step356816 : Forces 13 101 14 [1,5,0,8,12,9,2,0,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step356817 : Forces 13 101 14 [1,5,13,8,12,9,2,0,0,10,4,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step356818 : Forces 13 101 14 [1,5,0,8,12,9,2,13,0,10,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step356819 : Forces 13 101 14 [1,5,0,8,12,9,2,0,13,10,4,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step267205 : Forces 13 101 13 [1,5,0,8,12,9,2,0,0,10,4,3] [] Required := by
  refine splitGap ?_ step356816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356818⟩, step356819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267206 : Forces 13 101 13 [1,5,0,8,0,9,2,12,0,10,4,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step356820 : Forces 13 101 14 [1,5,0,8,0,9,2,0,12,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step356821 : Forces 13 101 14 [1,5,13,8,0,9,2,0,12,10,4,3] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step356822 : Forces 13 101 14 [1,5,0,8,13,9,2,0,12,10,4,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step356823 : Forces 13 101 14 [1,5,0,8,0,9,2,13,12,10,4,3] [] Required := by
  refine priced 1 [(1,p 0x529418c6)] ?_
  decide +kernel

theorem step267207 : Forces 13 101 13 [1,5,0,8,0,9,2,0,12,10,4,3] [] Required := by
  refine splitGap ?_ step356820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356821⟩, True.intro⟩, step356822⟩, True.intro⟩, True.intro⟩, step356823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179353 : Forces 13 101 12 [1,5,0,8,0,9,2,0,0,10,4,3] [] Required := by
  refine splitGap ?_ step267203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267204⟩, True.intro⟩, step267205⟩, True.intro⟩, True.intro⟩, step267206⟩, step267207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111793 : Forces 13 101 11 [1,5,0,8,0,9,2,0,0,10,4,3] [] Required := by
  refine advance 5 7 ?_ step179353
  decide +kernel

theorem step59411 : Forces 13 101 10 [1,5,0,8,0,9,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step111788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111789⟩, True.intro⟩, step111790⟩, True.intro⟩, True.intro⟩, step111791⟩, step111792⟩, step111793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111794 : Forces 13 101 11 [1,5,0,8,0,0,2,9,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step111795 : Forces 13 101 11 [1,5,10,8,0,0,2,9,0,0,4,3] [] Required := by
  refine priced 10001 [(1429,p 0x65525281293913c52902946),(1428,p 0x32992940949c7962948)] ?_
  decide +kernel

theorem step267208 : Forces 13 101 13 [1,5,0,8,10,0,2,9,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step267209 : Forces 13 101 13 [1,5,12,8,10,0,2,9,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step356824 : Forces 13 101 14 [1,5,0,8,10,12,2,9,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step356825 : Forces 13 101 14 [1,5,13,8,10,12,2,9,0,0,4,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step356826 : Forces 13 101 14 [1,5,0,8,10,12,2,9,13,0,4,3] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step433737 : Forces 13 101 16 [1,5,0,8,10,12,2,9,0,13,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433738 : Forces 13 101 16 [1,5,15,8,10,12,2,9,0,13,4,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433739 : Forces 13 101 16 [1,5,0,8,10,12,2,9,15,13,4,3] [] Required := by
  refine collision 3 7 8 11 32 ?_
  decide +kernel

theorem step407811 : Forces 13 101 15 [1,5,0,8,10,12,2,9,0,13,4,3] [] Required := by
  refine splitGap ?_ step433737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356827 : Forces 13 101 14 [1,5,0,8,10,12,2,9,0,13,4,3] [] Required := by
  refine advance 5 7 ?_ step407811
  decide +kernel

theorem step267210 : Forces 13 101 13 [1,5,0,8,10,12,2,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step356824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356826⟩, step356827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356828 : Forces 13 101 14 [1,5,0,8,10,0,2,9,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step356829 : Forces 13 101 14 [1,5,13,8,10,0,2,9,12,0,4,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step356830 : Forces 13 101 14 [1,5,0,8,10,13,2,9,12,0,4,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step356831 : Forces 13 101 14 [1,5,0,8,10,0,2,9,12,13,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step267211 : Forces 13 101 13 [1,5,0,8,10,0,2,9,12,0,4,3] [] Required := by
  refine splitGap ?_ step356828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356829⟩, True.intro⟩, True.intro⟩, step356830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356832 : Forces 13 101 14 [1,5,0,8,10,0,2,9,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356833 : Forces 13 101 14 [1,5,13,8,10,0,2,9,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step407812 : Forces 13 101 15 [1,5,0,8,10,13,2,9,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step407813 : Forces 13 101 15 [1,5,14,8,10,13,2,9,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step407814 : Forces 13 101 15 [1,5,0,8,10,13,2,9,14,12,4,3] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step356834 : Forces 13 101 14 [1,5,0,8,10,13,2,9,0,12,4,3] [] Required := by
  refine splitGap ?_ step407812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356835 : Forces 13 101 14 [1,5,0,8,10,0,2,9,13,12,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step267212 : Forces 13 101 13 [1,5,0,8,10,0,2,9,0,12,4,3] [] Required := by
  refine splitGap ?_ step356832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356833⟩, True.intro⟩, True.intro⟩, step356834⟩, True.intro⟩, True.intro⟩, step356835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179354 : Forces 13 101 12 [1,5,0,8,10,0,2,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step267208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267209⟩, True.intro⟩, True.intro⟩, step267210⟩, True.intro⟩, True.intro⟩, step267211⟩, step267212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111796 : Forces 13 101 11 [1,5,0,8,10,0,2,9,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step179354
  decide +kernel

theorem step356836 : Forces 13 101 14 [1,5,0,8,0,10,2,9,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step356837 : Forces 13 101 14 [1,5,13,8,0,10,2,9,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step356838 : Forces 13 101 14 [1,5,0,8,13,10,2,9,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step407815 : Forces 13 101 15 [1,5,0,8,0,10,2,9,13,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407816 : Forces 13 101 15 [1,5,14,8,0,10,2,9,13,0,4,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step407817 : Forces 13 101 15 [1,5,0,8,14,10,2,9,13,0,4,3] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step407818 : Forces 13 101 15 [1,5,0,8,0,10,2,9,13,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step356839 : Forces 13 101 14 [1,5,0,8,0,10,2,9,13,0,4,3] [] Required := by
  refine splitGap ?_ step407815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407816⟩, True.intro⟩, step407817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407819 : Forces 13 101 15 [1,5,0,8,0,10,2,9,0,13,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step407820 : Forces 13 101 15 [1,5,14,8,0,10,2,9,0,13,4,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step433740 : Forces 13 101 16 [1,5,0,8,14,10,2,9,0,13,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433741 : Forces 13 101 16 [1,5,15,8,14,10,2,9,0,13,4,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433742 : Forces 13 101 16 [1,5,0,8,14,10,2,9,15,13,4,3] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step407821 : Forces 13 101 15 [1,5,0,8,14,10,2,9,0,13,4,3] [] Required := by
  refine splitGap ?_ step433740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433743 : Forces 13 101 16 [1,5,0,8,0,10,2,9,14,13,4,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433744 : Forces 13 101 16 [1,5,15,8,0,10,2,9,14,13,4,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433745 : Forces 13 101 16 [1,5,0,8,15,10,2,9,14,13,4,3] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step407822 : Forces 13 101 15 [1,5,0,8,0,10,2,9,14,13,4,3] [] Required := by
  refine splitGap ?_ step433743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433744⟩, True.intro⟩, step433745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356840 : Forces 13 101 14 [1,5,0,8,0,10,2,9,0,13,4,3] [] Required := by
  refine splitGap ?_ step407819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407820⟩, True.intro⟩, step407821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267213 : Forces 13 101 13 [1,5,0,8,0,10,2,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step356836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356837⟩, True.intro⟩, step356838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356839⟩, step356840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179355 : Forces 13 101 12 [1,5,0,8,0,10,2,9,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267213
  decide +kernel

theorem step111797 : Forces 13 101 11 [1,5,0,8,0,10,2,9,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step179355
  decide +kernel

theorem step267214 : Forces 13 101 13 [1,5,0,8,0,0,2,9,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step356841 : Forces 13 101 14 [1,5,12,8,0,0,2,9,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step356842 : Forces 13 101 14 [1,5,12,8,13,0,2,9,10,0,4,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step407823 : Forces 13 101 15 [1,5,12,8,0,13,2,9,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step407824 : Forces 13 101 15 [1,5,12,8,14,13,2,9,10,0,4,3] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step407825 : Forces 13 101 15 [1,5,12,8,0,13,2,9,10,14,4,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step356843 : Forces 13 101 14 [1,5,12,8,0,13,2,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step407823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356844 : Forces 13 101 14 [1,5,12,8,0,0,2,9,10,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step267215 : Forces 13 101 13 [1,5,12,8,0,0,2,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step356841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356842⟩, step356843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356845 : Forces 13 101 14 [1,5,0,8,12,0,2,9,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step356846 : Forces 13 101 14 [1,5,13,8,12,0,2,9,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step407826 : Forces 13 101 15 [1,5,0,8,12,13,2,9,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407827 : Forces 13 101 15 [1,5,14,8,12,13,2,9,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step407828 : Forces 13 101 15 [1,5,0,8,12,13,2,9,10,14,4,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step356847 : Forces 13 101 14 [1,5,0,8,12,13,2,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step407826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356848 : Forces 13 101 14 [1,5,0,8,12,0,2,9,10,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267216 : Forces 13 101 13 [1,5,0,8,12,0,2,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step356845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356846⟩, True.intro⟩, True.intro⟩, step356847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356849 : Forces 13 101 14 [1,5,0,8,0,12,2,9,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step356850 : Forces 13 101 14 [1,5,13,8,0,12,2,9,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step356851 : Forces 13 101 14 [1,5,0,8,13,12,2,9,10,0,4,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step356852 : Forces 13 101 14 [1,5,0,8,0,12,2,9,10,13,4,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step267217 : Forces 13 101 13 [1,5,0,8,0,12,2,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step356849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356850⟩, True.intro⟩, step356851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267218 : Forces 13 101 13 [1,5,0,8,0,0,2,9,10,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step179356 : Forces 13 101 12 [1,5,0,8,0,0,2,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step267214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267215⟩, True.intro⟩, step267216⟩, step267217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111798 : Forces 13 101 11 [1,5,0,8,0,0,2,9,10,0,4,3] [] Required := by
  refine advance 6 8 ?_ step179356
  decide +kernel

theorem step267219 : Forces 13 101 13 [1,5,0,8,0,0,2,9,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step267220 : Forces 13 101 13 [1,5,12,8,0,0,2,9,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step356853 : Forces 13 101 14 [1,5,0,8,12,0,2,9,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step433746 : Forces 13 101 16 [1,5,13,8,12,0,2,9,0,10,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step433747 : Forces 13 101 16 [1,5,13,8,12,15,2,9,0,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step433748 : Forces 13 101 16 [1,5,13,8,12,0,2,9,15,10,4,3] [] Required := by
  refine collision 1 5 7 11 38 ?_
  decide +kernel

theorem step407829 : Forces 13 101 15 [1,5,13,8,12,0,2,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step433746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433747⟩, True.intro⟩, True.intro⟩, step433748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356854 : Forces 13 101 14 [1,5,13,8,12,0,2,9,0,10,4,3] [] Required := by
  refine advance 9 11 ?_ step407829
  decide +kernel

theorem step356855 : Forces 13 101 14 [1,5,0,8,12,13,2,9,0,10,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step356856 : Forces 13 101 14 [1,5,0,8,12,0,2,9,13,10,4,3] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step267221 : Forces 13 101 13 [1,5,0,8,12,0,2,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step356853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356854⟩, True.intro⟩, True.intro⟩, step356855⟩, True.intro⟩, True.intro⟩, step356856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267222 : Forces 13 101 13 [1,5,0,8,0,12,2,9,0,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step267223 : Forces 13 101 13 [1,5,0,8,0,0,2,9,12,10,4,3] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step179357 : Forces 13 101 12 [1,5,0,8,0,0,2,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step267219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267220⟩, True.intro⟩, step267221⟩, step267222⟩, True.intro⟩, True.intro⟩, step267223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111799 : Forces 13 101 11 [1,5,0,8,0,0,2,9,0,10,4,3] [] Required := by
  refine advance 6 8 ?_ step179357
  decide +kernel

theorem step59412 : Forces 13 101 10 [1,5,0,8,0,0,2,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step111794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111795⟩, True.intro⟩, step111796⟩, step111797⟩, True.intro⟩, True.intro⟩, step111798⟩, step111799⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
