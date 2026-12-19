import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87735 : Forces 13 101 10 [1,7,0,0,4,0,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step149772 : Forces 13 101 11 [1,7,9,0,4,0,6,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step149773 : Forces 13 101 11 [1,7,9,10,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step149774 : Forces 13 101 11 [1,7,9,0,4,10,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step149775 : Forces 13 101 11 [1,7,9,0,4,0,6,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step228507 : Forces 13 101 12 [1,7,9,0,4,0,6,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step228508 : Forces 13 101 12 [1,7,9,11,4,0,6,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step228509 : Forces 13 101 12 [1,7,9,0,4,11,6,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step228510 : Forces 13 101 12 [1,7,9,0,4,0,6,11,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step228511 : Forces 13 101 12 [1,7,9,0,4,0,6,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149776 : Forces 13 101 11 [1,7,9,0,4,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step228507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228508⟩, True.intro⟩, step228509⟩, True.intro⟩, step228510⟩, True.intro⟩, step228511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228512 : Forces 13 101 12 [1,7,9,0,4,0,6,0,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step228513 : Forces 13 101 12 [1,7,9,11,4,0,6,0,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step228514 : Forces 13 101 12 [1,7,9,0,4,11,6,0,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step228515 : Forces 13 101 12 [1,7,9,0,4,0,6,11,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step322052 : Forces 13 101 13 [1,7,9,0,4,0,6,0,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step322053 : Forces 13 101 13 [1,7,9,12,4,0,6,0,11,10,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step322054 : Forces 13 101 13 [1,7,9,0,4,12,6,0,11,10,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step425778 : Forces 13 101 15 [1,7,9,0,4,0,6,12,11,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step425779 : Forces 13 101 15 [1,7,9,14,4,0,6,12,11,10,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step425780 : Forces 13 101 15 [1,7,9,0,4,14,6,12,11,10,3,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step389792 : Forces 13 101 14 [1,7,9,0,4,0,6,12,11,10,3,2] [] Required := by
  refine splitGap ?_ step425778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425779⟩, True.intro⟩, step425780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322055 : Forces 13 101 13 [1,7,9,0,4,0,6,12,11,10,3,2] [] Required := by
  refine advance 9 11 ?_ step389792
  decide +kernel

theorem step228516 : Forces 13 101 12 [1,7,9,0,4,0,6,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step322052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322053⟩, True.intro⟩, step322054⟩, True.intro⟩, step322055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149777 : Forces 13 101 11 [1,7,9,0,4,0,6,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step228512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228513⟩, True.intro⟩, step228514⟩, True.intro⟩, step228515⟩, step228516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87736 : Forces 13 101 10 [1,7,9,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149773⟩, True.intro⟩, step149774⟩, True.intro⟩, step149775⟩, step149776⟩, step149777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149778 : Forces 13 101 11 [1,7,0,9,4,0,6,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step149779 : Forces 13 101 11 [1,7,10,9,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step228517 : Forces 13 101 12 [1,7,0,9,4,10,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step228518 : Forces 13 101 12 [1,7,11,9,4,10,6,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step322056 : Forces 13 101 13 [1,7,0,9,4,10,6,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step322057 : Forces 13 101 13 [1,7,12,9,4,10,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step322058 : Forces 13 101 13 [1,7,0,9,4,10,6,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step322059 : Forces 13 101 13 [1,7,0,9,4,10,6,11,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228519 : Forces 13 101 12 [1,7,0,9,4,10,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step322056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322058⟩, step322059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322060 : Forces 13 101 13 [1,7,0,9,4,10,6,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322061 : Forces 13 101 13 [1,7,12,9,4,10,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step322062 : Forces 13 101 13 [1,7,0,9,4,10,6,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step322063 : Forces 13 101 13 [1,7,0,9,4,10,6,0,11,12,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step228520 : Forces 13 101 12 [1,7,0,9,4,10,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step322060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322062⟩, True.intro⟩, step322063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228521 : Forces 13 101 12 [1,7,0,9,4,10,6,0,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step149780 : Forces 13 101 11 [1,7,0,9,4,10,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step228517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228519⟩, step228520⟩, step228521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228522 : Forces 13 101 12 [1,7,0,9,4,0,6,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step322064 : Forces 13 101 13 [1,7,11,9,4,0,6,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step322065 : Forces 13 101 13 [1,7,11,9,4,12,6,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step322066 : Forces 13 101 13 [1,7,11,9,4,0,6,10,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step425781 : Forces 13 101 15 [1,7,11,9,4,0,6,10,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step425782 : Forces 13 101 15 [1,7,11,9,4,14,6,10,0,12,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step425783 : Forces 13 101 15 [1,7,11,9,4,0,6,10,14,12,3,2] [] Required := by
  refine collision 1 5 8 12 31 ?_
  decide +kernel

theorem step389793 : Forces 13 101 14 [1,7,11,9,4,0,6,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step425781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425782⟩, True.intro⟩, True.intro⟩, step425783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322067 : Forces 13 101 13 [1,7,11,9,4,0,6,10,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step389793
  decide +kernel

theorem step228523 : Forces 13 101 12 [1,7,11,9,4,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step322064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322065⟩, True.intro⟩, True.intro⟩, step322066⟩, step322067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322068 : Forces 13 101 13 [1,7,0,9,4,11,6,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step322069 : Forces 13 101 13 [1,7,12,9,4,11,6,10,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step425784 : Forces 13 101 15 [1,7,0,9,4,11,6,10,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425785 : Forces 13 101 15 [1,7,14,9,4,11,6,10,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step425786 : Forces 13 101 15 [1,7,0,9,4,11,6,10,12,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step389794 : Forces 13 101 14 [1,7,0,9,4,11,6,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step425784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322070 : Forces 13 101 13 [1,7,0,9,4,11,6,10,12,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389794
  decide +kernel

theorem step322071 : Forces 13 101 13 [1,7,0,9,4,11,6,10,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228524 : Forces 13 101 12 [1,7,0,9,4,11,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step322068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322070⟩, step322071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322072 : Forces 13 101 13 [1,7,0,9,4,0,6,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322073 : Forces 13 101 13 [1,7,12,9,4,0,6,10,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step322074 : Forces 13 101 13 [1,7,0,9,4,12,6,10,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step425787 : Forces 13 101 15 [1,7,0,9,4,0,6,10,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425788 : Forces 13 101 15 [1,7,14,9,4,0,6,10,11,12,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step425789 : Forces 13 101 15 [1,7,0,9,4,14,6,10,11,12,3,2] [] Required := by
  refine collision 3 7 7 10 33 ?_
  decide +kernel

theorem step389795 : Forces 13 101 14 [1,7,0,9,4,0,6,10,11,12,3,2] [] Required := by
  refine splitGap ?_ step425787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425788⟩, True.intro⟩, True.intro⟩, step425789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322075 : Forces 13 101 13 [1,7,0,9,4,0,6,10,11,12,3,2] [] Required := by
  refine advance 3 5 ?_ step389795
  decide +kernel

theorem step228525 : Forces 13 101 12 [1,7,0,9,4,0,6,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step322072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322073⟩, True.intro⟩, True.intro⟩, step322074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228526 : Forces 13 101 12 [1,7,0,9,4,0,6,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149781 : Forces 13 101 11 [1,7,0,9,4,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step228522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228523⟩, True.intro⟩, True.intro⟩, step228524⟩, True.intro⟩, True.intro⟩, step228525⟩, step228526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228527 : Forces 13 101 12 [1,7,0,9,4,0,6,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step228528 : Forces 13 101 12 [1,7,11,9,4,0,6,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step322076 : Forces 13 101 13 [1,7,0,9,4,11,6,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322077 : Forces 13 101 13 [1,7,12,9,4,11,6,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step425790 : Forces 13 101 15 [1,7,0,9,4,11,6,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425791 : Forces 13 101 15 [1,7,14,9,4,11,6,12,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step425792 : Forces 13 101 15 [1,7,0,9,4,11,6,12,10,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step389796 : Forces 13 101 14 [1,7,0,9,4,11,6,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step425790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322078 : Forces 13 101 13 [1,7,0,9,4,11,6,12,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389796
  decide +kernel

theorem step322079 : Forces 13 101 13 [1,7,0,9,4,11,6,0,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228529 : Forces 13 101 12 [1,7,0,9,4,11,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step322076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322078⟩, True.intro⟩, step322079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322080 : Forces 13 101 13 [1,7,0,9,4,0,6,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322081 : Forces 13 101 13 [1,7,12,9,4,0,6,11,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step425793 : Forces 13 101 15 [1,7,0,9,4,12,6,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425794 : Forces 13 101 15 [1,7,14,9,4,12,6,11,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step425795 : Forces 13 101 15 [1,7,0,9,4,12,6,11,10,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step389797 : Forces 13 101 14 [1,7,0,9,4,12,6,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step425793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322082 : Forces 13 101 13 [1,7,0,9,4,12,6,11,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389797
  decide +kernel

theorem step322083 : Forces 13 101 13 [1,7,0,9,4,0,6,11,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228530 : Forces 13 101 12 [1,7,0,9,4,0,6,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step322080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322081⟩, True.intro⟩, True.intro⟩, step322082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322084 : Forces 13 101 13 [1,7,0,9,4,0,6,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step322085 : Forces 13 101 13 [1,7,12,9,4,0,6,0,10,11,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step322086 : Forces 13 101 13 [1,7,0,9,4,12,6,0,10,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step442042 : Forces 13 101 16 [1,7,0,9,4,0,6,12,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442043 : Forces 13 101 16 [1,7,15,9,4,0,6,12,10,11,3,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step442044 : Forces 13 101 16 [1,7,0,9,4,15,6,12,10,11,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step425796 : Forces 13 101 15 [1,7,0,9,4,0,6,12,10,11,3,2] [] Required := by
  refine splitGap ?_ step442042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442043⟩, True.intro⟩, True.intro⟩, step442044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389798 : Forces 13 101 14 [1,7,0,9,4,0,6,12,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425796
  decide +kernel

theorem step322087 : Forces 13 101 13 [1,7,0,9,4,0,6,12,10,11,3,2] [] Required := by
  refine advance 3 5 ?_ step389798
  decide +kernel

theorem step228531 : Forces 13 101 12 [1,7,0,9,4,0,6,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step322084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322085⟩, True.intro⟩, True.intro⟩, step322086⟩, True.intro⟩, step322087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149782 : Forces 13 101 11 [1,7,0,9,4,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step228527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228528⟩, True.intro⟩, True.intro⟩, step228529⟩, True.intro⟩, step228530⟩, True.intro⟩, step228531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149783 : Forces 13 101 11 [1,7,0,9,4,0,6,0,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step87737 : Forces 13 101 10 [1,7,0,9,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149779⟩, True.intro⟩, True.intro⟩, step149780⟩, True.intro⟩, step149781⟩, step149782⟩, step149783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149784 : Forces 13 101 11 [1,7,0,0,4,9,6,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step228532 : Forces 13 101 12 [1,7,10,0,4,9,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step228533 : Forces 13 101 12 [1,7,10,11,4,9,6,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step228534 : Forces 13 101 12 [1,7,10,0,4,9,6,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step322088 : Forces 13 101 13 [1,7,10,0,4,9,6,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step322089 : Forces 13 101 13 [1,7,10,12,4,9,6,0,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step322090 : Forces 13 101 13 [1,7,10,0,4,9,6,12,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step322091 : Forces 13 101 13 [1,7,10,0,4,9,6,0,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228535 : Forces 13 101 12 [1,7,10,0,4,9,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step322088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322090⟩, True.intro⟩, step322091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228536 : Forces 13 101 12 [1,7,10,0,4,9,6,0,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x1344841c2908)] ?_
  decide +kernel

theorem step149785 : Forces 13 101 11 [1,7,10,0,4,9,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step228532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228534⟩, step228535⟩, step228536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228537 : Forces 13 101 12 [1,7,0,10,4,9,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step228538 : Forces 13 101 12 [1,7,11,10,4,9,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step322092 : Forces 13 101 13 [1,7,0,10,4,9,6,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step322093 : Forces 13 101 13 [1,7,12,10,4,9,6,11,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step322094 : Forces 13 101 13 [1,7,0,10,4,9,6,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step322095 : Forces 13 101 13 [1,7,0,10,4,9,6,11,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228539 : Forces 13 101 12 [1,7,0,10,4,9,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step322092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322094⟩, step322095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322096 : Forces 13 101 13 [1,7,0,10,4,9,6,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322097 : Forces 13 101 13 [1,7,12,10,4,9,6,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step322098 : Forces 13 101 13 [1,7,0,10,4,9,6,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step322099 : Forces 13 101 13 [1,7,0,10,4,9,6,0,11,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step228540 : Forces 13 101 12 [1,7,0,10,4,9,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step322096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322098⟩, True.intro⟩, step322099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228541 : Forces 13 101 12 [1,7,0,10,4,9,6,0,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149786 : Forces 13 101 11 [1,7,0,10,4,9,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step228537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228539⟩, step228540⟩, step228541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228542 : Forces 13 101 12 [1,7,0,0,4,9,6,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step228543 : Forces 13 101 12 [1,7,11,0,4,9,6,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step228544 : Forces 13 101 12 [1,7,0,11,4,9,6,10,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step322100 : Forces 13 101 13 [1,7,0,0,4,9,6,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322101 : Forces 13 101 13 [1,7,12,0,4,9,6,10,11,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step322102 : Forces 13 101 13 [1,7,0,12,4,9,6,10,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step322103 : Forces 13 101 13 [1,7,0,0,4,9,6,10,11,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step228545 : Forces 13 101 12 [1,7,0,0,4,9,6,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step322100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322101⟩, step322102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228546 : Forces 13 101 12 [1,7,0,0,4,9,6,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149787 : Forces 13 101 11 [1,7,0,0,4,9,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step228542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228543⟩, step228544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228545⟩, step228546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228547 : Forces 13 101 12 [1,7,0,0,4,9,6,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step228548 : Forces 13 101 12 [1,7,11,0,4,9,6,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step228549 : Forces 13 101 12 [1,7,0,11,4,9,6,0,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step322104 : Forces 13 101 13 [1,7,0,0,4,9,6,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322105 : Forces 13 101 13 [1,7,12,0,4,9,6,11,10,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step425797 : Forces 13 101 15 [1,7,0,12,4,9,6,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425798 : Forces 13 101 15 [1,7,14,12,4,9,6,11,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step425799 : Forces 13 101 15 [1,7,0,12,4,9,6,11,10,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step389799 : Forces 13 101 14 [1,7,0,12,4,9,6,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step425797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322106 : Forces 13 101 13 [1,7,0,12,4,9,6,11,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389799
  decide +kernel

theorem step322107 : Forces 13 101 13 [1,7,0,0,4,9,6,11,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228550 : Forces 13 101 12 [1,7,0,0,4,9,6,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step322104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322105⟩, step322106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228551 : Forces 13 101 12 [1,7,0,0,4,9,6,0,10,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] ?_
  decide +kernel

theorem step149788 : Forces 13 101 11 [1,7,0,0,4,9,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step228547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228548⟩, step228549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228550⟩, True.intro⟩, step228551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149789 : Forces 13 101 11 [1,7,0,0,4,9,6,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87738 : Forces 13 101 10 [1,7,0,0,4,9,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149785⟩, step149786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149787⟩, step149788⟩, step149789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149790 : Forces 13 101 11 [1,7,0,0,4,0,6,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step228552 : Forces 13 101 12 [1,7,10,0,4,0,6,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step228553 : Forces 13 101 12 [1,7,10,11,4,0,6,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step228554 : Forces 13 101 12 [1,7,10,0,4,11,6,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step322108 : Forces 13 101 13 [1,7,10,0,4,0,6,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322109 : Forces 13 101 13 [1,7,10,12,4,0,6,9,11,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step322110 : Forces 13 101 13 [1,7,10,0,4,12,6,9,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step322111 : Forces 13 101 13 [1,7,10,0,4,0,6,9,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228555 : Forces 13 101 12 [1,7,10,0,4,0,6,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step322108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322109⟩, True.intro⟩, step322110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322112 : Forces 13 101 13 [1,7,10,0,4,0,6,9,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step322113 : Forces 13 101 13 [1,7,10,12,4,0,6,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step322114 : Forces 13 101 13 [1,7,10,0,4,12,6,9,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step389800 : Forces 13 101 14 [1,7,10,0,4,0,6,9,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step389801 : Forces 13 101 14 [1,7,10,13,4,0,6,9,12,11,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step389802 : Forces 13 101 14 [1,7,10,0,4,13,6,9,12,11,3,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step322115 : Forces 13 101 13 [1,7,10,0,4,0,6,9,12,11,3,2] [] Required := by
  refine splitGap ?_ step389800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389801⟩, True.intro⟩, step389802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228556 : Forces 13 101 12 [1,7,10,0,4,0,6,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step322112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322113⟩, True.intro⟩, step322114⟩, True.intro⟩, True.intro⟩, step322115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149791 : Forces 13 101 11 [1,7,10,0,4,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step228552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228553⟩, True.intro⟩, step228554⟩, True.intro⟩, True.intro⟩, step228555⟩, step228556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228557 : Forces 13 101 12 [1,7,0,10,4,0,6,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step322116 : Forces 13 101 13 [1,7,11,10,4,0,6,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step322117 : Forces 13 101 13 [1,7,11,10,4,12,6,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step322118 : Forces 13 101 13 [1,7,11,10,4,0,6,9,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step322119 : Forces 13 101 13 [1,7,11,10,4,0,6,9,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step228558 : Forces 13 101 12 [1,7,11,10,4,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step322116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322117⟩, True.intro⟩, True.intro⟩, step322118⟩, step322119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228559 : Forces 13 101 12 [1,7,0,10,4,11,6,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step322120 : Forces 13 101 13 [1,7,0,10,4,0,6,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322121 : Forces 13 101 13 [1,7,12,10,4,0,6,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step322122 : Forces 13 101 13 [1,7,0,10,4,12,6,9,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step322123 : Forces 13 101 13 [1,7,0,10,4,0,6,9,11,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step228560 : Forces 13 101 12 [1,7,0,10,4,0,6,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step322120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322121⟩, True.intro⟩, True.intro⟩, step322122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228561 : Forces 13 101 12 [1,7,0,10,4,0,6,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149792 : Forces 13 101 11 [1,7,0,10,4,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step228557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228558⟩, True.intro⟩, True.intro⟩, step228559⟩, True.intro⟩, True.intro⟩, step228560⟩, step228561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228562 : Forces 13 101 12 [1,7,0,0,4,10,6,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step322124 : Forces 13 101 13 [1,7,11,0,4,10,6,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step322125 : Forces 13 101 13 [1,7,11,12,4,10,6,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step389803 : Forces 13 101 14 [1,7,11,0,4,10,6,9,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389804 : Forces 13 101 14 [1,7,11,13,4,10,6,9,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step389805 : Forces 13 101 14 [1,7,11,0,4,10,6,9,12,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step322126 : Forces 13 101 13 [1,7,11,0,4,10,6,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step389803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322127 : Forces 13 101 13 [1,7,11,0,4,10,6,9,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step228563 : Forces 13 101 12 [1,7,11,0,4,10,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step322124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322126⟩, step322127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228564 : Forces 13 101 12 [1,7,0,11,4,10,6,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step228565 : Forces 13 101 12 [1,7,0,0,4,10,6,9,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step228566 : Forces 13 101 12 [1,7,0,0,4,10,6,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step149793 : Forces 13 101 11 [1,7,0,0,4,10,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step228562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228563⟩, step228564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228565⟩, step228566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228567 : Forces 13 101 12 [1,7,0,0,4,0,6,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step228568 : Forces 13 101 12 [1,7,11,0,4,0,6,9,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step228569 : Forces 13 101 12 [1,7,0,11,4,0,6,9,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step228570 : Forces 13 101 12 [1,7,0,0,4,11,6,9,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step228571 : Forces 13 101 12 [1,7,0,0,4,0,6,9,10,11,3,2] [] Required := by
  refine priced 10001 [(909,p 0x990628f2c518828c2),(455,p 0x78e628b1c318818c2)] ?_
  decide +kernel

theorem step149794 : Forces 13 101 11 [1,7,0,0,4,0,6,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step228567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228568⟩, step228569⟩, True.intro⟩, step228570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149795 : Forces 13 101 11 [1,7,0,0,4,0,6,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87739 : Forces 13 101 10 [1,7,0,0,4,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step149790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149791⟩, step149792⟩, True.intro⟩, step149793⟩, True.intro⟩, True.intro⟩, step149794⟩, step149795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149796 : Forces 13 101 11 [1,7,0,0,4,0,6,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step228572 : Forces 13 101 12 [1,7,10,0,4,0,6,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step322128 : Forces 13 101 13 [1,7,10,11,4,0,6,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step322129 : Forces 13 101 13 [1,7,10,11,4,12,6,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step322130 : Forces 13 101 13 [1,7,10,11,4,0,6,12,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step322131 : Forces 13 101 13 [1,7,10,11,4,0,6,0,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228573 : Forces 13 101 12 [1,7,10,11,4,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step322128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322129⟩, True.intro⟩, step322130⟩, True.intro⟩, step322131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228574 : Forces 13 101 12 [1,7,10,0,4,11,6,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step228575 : Forces 13 101 12 [1,7,10,0,4,0,6,11,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step322132 : Forces 13 101 13 [1,7,10,0,4,0,6,0,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step322133 : Forces 13 101 13 [1,7,10,12,4,0,6,0,9,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step322134 : Forces 13 101 13 [1,7,10,0,4,12,6,0,9,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step322135 : Forces 13 101 13 [1,7,10,0,4,0,6,12,9,11,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step228576 : Forces 13 101 12 [1,7,10,0,4,0,6,0,9,11,3,2] [] Required := by
  refine splitGap ?_ step322132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322133⟩, True.intro⟩, step322134⟩, True.intro⟩, step322135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149797 : Forces 13 101 11 [1,7,10,0,4,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step228572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228573⟩, True.intro⟩, step228574⟩, True.intro⟩, step228575⟩, True.intro⟩, step228576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228577 : Forces 13 101 12 [1,7,0,10,4,0,6,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step322136 : Forces 13 101 13 [1,7,11,10,4,0,6,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step322137 : Forces 13 101 13 [1,7,11,10,4,12,6,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step322138 : Forces 13 101 13 [1,7,11,10,4,0,6,12,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step322139 : Forces 13 101 13 [1,7,11,10,4,0,6,0,9,12,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step228578 : Forces 13 101 12 [1,7,11,10,4,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step322136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322137⟩, True.intro⟩, step322138⟩, True.intro⟩, step322139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322140 : Forces 13 101 13 [1,7,0,10,4,11,6,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322141 : Forces 13 101 13 [1,7,12,10,4,11,6,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step322142 : Forces 13 101 13 [1,7,0,10,4,11,6,12,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step322143 : Forces 13 101 13 [1,7,0,10,4,11,6,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228579 : Forces 13 101 12 [1,7,0,10,4,11,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step322140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322142⟩, True.intro⟩, step322143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322144 : Forces 13 101 13 [1,7,0,10,4,0,6,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322145 : Forces 13 101 13 [1,7,12,10,4,0,6,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step322146 : Forces 13 101 13 [1,7,0,10,4,12,6,11,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step322147 : Forces 13 101 13 [1,7,0,10,4,0,6,11,9,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228580 : Forces 13 101 12 [1,7,0,10,4,0,6,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step322144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322145⟩, True.intro⟩, True.intro⟩, step322146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228581 : Forces 13 101 12 [1,7,0,10,4,0,6,0,9,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149798 : Forces 13 101 11 [1,7,0,10,4,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step228577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228578⟩, True.intro⟩, True.intro⟩, step228579⟩, True.intro⟩, step228580⟩, True.intro⟩, step228581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228582 : Forces 13 101 12 [1,7,0,0,4,10,6,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step322148 : Forces 13 101 13 [1,7,11,0,4,10,6,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step322149 : Forces 13 101 13 [1,7,11,12,4,10,6,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step322150 : Forces 13 101 13 [1,7,11,0,4,10,6,12,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step322151 : Forces 13 101 13 [1,7,11,0,4,10,6,0,9,12,3,2] [] Required := by
  refine priced 10001 [(1429,p 0x132107162106),(1428,p 0x4c841c2908),(1429,p 0x84202908)] ?_
  decide +kernel

theorem step228583 : Forces 13 101 12 [1,7,11,0,4,10,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step322148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322150⟩, True.intro⟩, step322151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322152 : Forces 13 101 13 [1,7,0,11,4,10,6,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322153 : Forces 13 101 13 [1,7,12,11,4,10,6,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step389806 : Forces 13 101 14 [1,7,0,11,4,10,6,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389807 : Forces 13 101 14 [1,7,13,11,4,10,6,12,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step389808 : Forces 13 101 14 [1,7,0,11,4,10,6,12,9,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step322154 : Forces 13 101 13 [1,7,0,11,4,10,6,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step389806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322155 : Forces 13 101 13 [1,7,0,11,4,10,6,0,9,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228584 : Forces 13 101 12 [1,7,0,11,4,10,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step322152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322154⟩, True.intro⟩, step322155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228585 : Forces 13 101 12 [1,7,0,0,4,10,6,11,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step228586 : Forces 13 101 12 [1,7,0,0,4,10,6,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step149799 : Forces 13 101 11 [1,7,0,0,4,10,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step228582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228583⟩, step228584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228585⟩, True.intro⟩, step228586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228587 : Forces 13 101 12 [1,7,0,0,4,0,6,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step228588 : Forces 13 101 12 [1,7,11,0,4,0,6,10,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step322156 : Forces 13 101 13 [1,7,0,11,4,0,6,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322157 : Forces 13 101 13 [1,7,12,11,4,0,6,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step322158 : Forces 13 101 13 [1,7,0,11,4,12,6,10,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step322159 : Forces 13 101 13 [1,7,0,11,4,0,6,10,9,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228589 : Forces 13 101 12 [1,7,0,11,4,0,6,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step322156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322157⟩, True.intro⟩, True.intro⟩, step322158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322160 : Forces 13 101 13 [1,7,0,0,4,11,6,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322161 : Forces 13 101 13 [1,7,12,0,4,11,6,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step322162 : Forces 13 101 13 [1,7,0,12,4,11,6,10,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step322163 : Forces 13 101 13 [1,7,0,0,4,11,6,10,9,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228590 : Forces 13 101 12 [1,7,0,0,4,11,6,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step322160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322161⟩, step322162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228591 : Forces 13 101 12 [1,7,0,0,4,0,6,10,9,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149800 : Forces 13 101 11 [1,7,0,0,4,0,6,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step228587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228588⟩, step228589⟩, True.intro⟩, step228590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228592 : Forces 13 101 12 [1,7,0,0,4,0,6,0,9,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step228593 : Forces 13 101 12 [1,7,11,0,4,0,6,0,9,10,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step228594 : Forces 13 101 12 [1,7,0,11,4,0,6,0,9,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step228595 : Forces 13 101 12 [1,7,0,0,4,11,6,0,9,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step228596 : Forces 13 101 12 [1,7,0,0,4,0,6,11,9,10,3,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step149801 : Forces 13 101 11 [1,7,0,0,4,0,6,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step228592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228593⟩, step228594⟩, True.intro⟩, step228595⟩, True.intro⟩, step228596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87740 : Forces 13 101 10 [1,7,0,0,4,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step149796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149797⟩, step149798⟩, True.intro⟩, step149799⟩, True.intro⟩, step149800⟩, True.intro⟩, step149801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149802 : Forces 13 101 11 [1,7,0,0,4,0,6,0,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step228597 : Forces 13 101 12 [1,7,10,0,4,0,6,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step228598 : Forces 13 101 12 [1,7,10,11,4,0,6,0,0,9,3,2] [] Required := by
  refine priced 16 [(2,p 0xca64a0e3c73143188),(1,p 0x4d121071e318a),(3,p 0x1344841c318c)] ?_
  decide +kernel

theorem step228599 : Forces 13 101 12 [1,7,10,0,4,11,6,0,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step228600 : Forces 13 101 12 [1,7,10,0,4,0,6,11,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step228601 : Forces 13 101 12 [1,7,10,0,4,0,6,0,11,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step149803 : Forces 13 101 11 [1,7,10,0,4,0,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step228597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228598⟩, True.intro⟩, step228599⟩, True.intro⟩, step228600⟩, step228601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149804 : Forces 13 101 11 [1,7,0,10,4,0,6,0,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step149805 : Forces 13 101 11 [1,7,0,0,4,10,6,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step228602 : Forces 13 101 12 [1,7,0,0,4,0,6,10,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step389809 : Forces 13 101 14 [1,7,11,0,4,0,6,10,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step389810 : Forces 13 101 14 [1,7,11,13,4,0,6,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step389811 : Forces 13 101 14 [1,7,11,0,4,13,6,10,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step442045 : Forces 13 101 16 [1,7,11,0,4,0,6,10,13,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step442046 : Forces 13 101 16 [1,7,11,15,4,0,6,10,13,9,3,2] [] Required := by
  refine collision 1 5 7 12 37 ?_
  decide +kernel

theorem step442047 : Forces 13 101 16 [1,7,11,0,4,15,6,10,13,9,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step425800 : Forces 13 101 15 [1,7,11,0,4,0,6,10,13,9,3,2] [] Required := by
  refine splitGap ?_ step442045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442046⟩, True.intro⟩, step442047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389812 : Forces 13 101 14 [1,7,11,0,4,0,6,10,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425800
  decide +kernel

theorem step322164 : Forces 13 101 13 [1,7,11,0,4,0,6,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step389809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389810⟩, True.intro⟩, step389811⟩, True.intro⟩, True.intro⟩, step389812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228603 : Forces 13 101 12 [1,7,11,0,4,0,6,10,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step322164
  decide +kernel

theorem step228604 : Forces 13 101 12 [1,7,0,11,4,0,6,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step228605 : Forces 13 101 12 [1,7,0,0,4,11,6,10,0,9,3,2] [] Required := by
  refine priced 10001 [(526,p 0x19292812938d1c318818c2),(2106,p 0x992940b1c318818c2),(2105,p 0x25291618c6)] ?_
  decide +kernel

theorem step389813 : Forces 13 101 14 [1,7,0,0,4,0,6,10,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step389814 : Forces 13 101 14 [1,7,13,0,4,0,6,10,11,9,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step389815 : Forces 13 101 14 [1,7,0,13,4,0,6,10,11,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step389816 : Forces 13 101 14 [1,7,0,0,4,13,6,10,11,9,3,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step322165 : Forces 13 101 13 [1,7,0,0,4,0,6,10,11,9,3,2] [] Required := by
  refine splitGap ?_ step389813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389814⟩, step389815⟩, True.intro⟩, step389816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228606 : Forces 13 101 12 [1,7,0,0,4,0,6,10,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step322165
  decide +kernel

theorem step149806 : Forces 13 101 11 [1,7,0,0,4,0,6,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step228602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228603⟩, step228604⟩, True.intro⟩, step228605⟩, True.intro⟩, True.intro⟩, step228606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228607 : Forces 13 101 12 [1,7,0,0,4,0,6,0,10,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step228608 : Forces 13 101 12 [1,7,11,0,4,0,6,0,10,9,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step389817 : Forces 13 101 14 [1,7,0,11,4,0,6,0,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step389818 : Forces 13 101 14 [1,7,13,11,4,0,6,0,10,9,3,2] [] Required := by
  refine collision 2 4 8 12 24 ?_
  decide +kernel

theorem step389819 : Forces 13 101 14 [1,7,0,11,4,13,6,0,10,9,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step389820 : Forces 13 101 14 [1,7,0,11,4,0,6,13,10,9,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step322166 : Forces 13 101 13 [1,7,0,11,4,0,6,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step389817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389818⟩, True.intro⟩, True.intro⟩, step389819⟩, True.intro⟩, step389820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228609 : Forces 13 101 12 [1,7,0,11,4,0,6,0,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step322166
  decide +kernel

theorem step228610 : Forces 13 101 12 [1,7,0,0,4,11,6,0,10,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] ?_
  decide +kernel

theorem step228611 : Forces 13 101 12 [1,7,0,0,4,0,6,11,10,9,3,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step149807 : Forces 13 101 11 [1,7,0,0,4,0,6,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step228607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228608⟩, step228609⟩, True.intro⟩, step228610⟩, True.intro⟩, step228611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87741 : Forces 13 101 10 [1,7,0,0,4,0,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step149802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149803⟩, step149804⟩, True.intro⟩, step149805⟩, True.intro⟩, step149806⟩, step149807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42390 : Forces 13 101 9 [1,7,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87736⟩, step87737⟩, True.intro⟩, step87738⟩, True.intro⟩, step87739⟩, step87740⟩, step87741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19156 : Forces 13 101 8 [1,7,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42390
  decide +kernel

end Pure13L101
