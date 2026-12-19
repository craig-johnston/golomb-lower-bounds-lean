import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31772 : Forces 13 101 9 [1,3,0,5,0,0,6,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step31773 : Forces 13 101 9 [1,3,8,5,0,0,6,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step123219 : Forces 13 101 11 [1,3,0,5,8,0,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123220 : Forces 13 101 11 [1,3,10,5,8,0,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step196791 : Forces 13 101 12 [1,3,0,5,8,10,6,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step196792 : Forces 13 101 12 [1,3,11,5,8,10,6,0,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step286139 : Forces 13 101 13 [1,3,0,5,8,10,6,11,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step286140 : Forces 13 101 13 [1,3,12,5,8,10,6,11,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step286141 : Forces 13 101 13 [1,3,0,5,8,10,6,11,12,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step413079 : Forces 13 101 15 [1,3,0,5,8,10,6,11,0,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413080 : Forces 13 101 15 [1,3,14,5,8,10,6,11,0,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step413081 : Forces 13 101 15 [1,3,0,5,8,10,6,11,14,12,7,2] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step366890 : Forces 13 101 14 [1,3,0,5,8,10,6,11,0,12,7,2] [] Required := by
  refine splitGap ?_ step413079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286142 : Forces 13 101 13 [1,3,0,5,8,10,6,11,0,12,7,2] [] Required := by
  refine advance 3 5 ?_ step366890
  decide +kernel

theorem step196793 : Forces 13 101 12 [1,3,0,5,8,10,6,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step286139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286141⟩, step286142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286143 : Forces 13 101 13 [1,3,0,5,8,10,6,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286144 : Forces 13 101 13 [1,3,12,5,8,10,6,0,11,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step286145 : Forces 13 101 13 [1,3,0,5,8,10,6,12,11,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step286146 : Forces 13 101 13 [1,3,0,5,8,10,6,0,11,12,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step196794 : Forces 13 101 12 [1,3,0,5,8,10,6,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step286143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286145⟩, True.intro⟩, step286146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196795 : Forces 13 101 12 [1,3,0,5,8,10,6,0,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step123221 : Forces 13 101 11 [1,3,0,5,8,10,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step196791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196793⟩, step196794⟩, step196795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196796 : Forces 13 101 12 [1,3,0,5,8,0,6,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step196797 : Forces 13 101 12 [1,3,11,5,8,0,6,10,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step286147 : Forces 13 101 13 [1,3,0,5,8,11,6,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step286148 : Forces 13 101 13 [1,3,12,5,8,11,6,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step413082 : Forces 13 101 15 [1,3,0,5,8,11,6,10,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413083 : Forces 13 101 15 [1,3,14,5,8,11,6,10,12,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step413084 : Forces 13 101 15 [1,3,0,5,8,11,6,10,12,14,7,2] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step366891 : Forces 13 101 14 [1,3,0,5,8,11,6,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step413082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286149 : Forces 13 101 13 [1,3,0,5,8,11,6,10,12,0,7,2] [] Required := by
  refine advance 3 5 ?_ step366891
  decide +kernel

theorem step286150 : Forces 13 101 13 [1,3,0,5,8,11,6,10,0,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step196798 : Forces 13 101 12 [1,3,0,5,8,11,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step286147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286149⟩, step286150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286151 : Forces 13 101 13 [1,3,0,5,8,0,6,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286152 : Forces 13 101 13 [1,3,12,5,8,0,6,10,11,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step413085 : Forces 13 101 15 [1,3,0,5,8,12,6,10,11,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413086 : Forces 13 101 15 [1,3,14,5,8,12,6,10,11,0,7,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step413087 : Forces 13 101 15 [1,3,0,5,8,12,6,10,11,14,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step366892 : Forces 13 101 14 [1,3,0,5,8,12,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step413085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286153 : Forces 13 101 13 [1,3,0,5,8,12,6,10,11,0,7,2] [] Required := by
  refine advance 3 5 ?_ step366892
  decide +kernel

theorem step286154 : Forces 13 101 13 [1,3,0,5,8,0,6,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step196799 : Forces 13 101 12 [1,3,0,5,8,0,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step286151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286152⟩, True.intro⟩, True.intro⟩, step286153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286155 : Forces 13 101 13 [1,3,0,5,8,0,6,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286156 : Forces 13 101 13 [1,3,12,5,8,0,6,10,0,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286157 : Forces 13 101 13 [1,3,0,5,8,12,6,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step413088 : Forces 13 101 15 [1,3,0,5,8,0,6,10,12,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413089 : Forces 13 101 15 [1,3,14,5,8,0,6,10,12,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step413090 : Forces 13 101 15 [1,3,0,5,8,14,6,10,12,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step366893 : Forces 13 101 14 [1,3,0,5,8,0,6,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step413088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413089⟩, True.intro⟩, True.intro⟩, step413090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286158 : Forces 13 101 13 [1,3,0,5,8,0,6,10,12,11,7,2] [] Required := by
  refine advance 3 5 ?_ step366893
  decide +kernel

theorem step196800 : Forces 13 101 12 [1,3,0,5,8,0,6,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step286155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286156⟩, True.intro⟩, True.intro⟩, step286157⟩, True.intro⟩, True.intro⟩, step286158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123222 : Forces 13 101 11 [1,3,0,5,8,0,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step196796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196797⟩, True.intro⟩, True.intro⟩, step196798⟩, True.intro⟩, True.intro⟩, step196799⟩, step196800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196801 : Forces 13 101 12 [1,3,0,5,8,0,6,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step196802 : Forces 13 101 12 [1,3,11,5,8,0,6,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step286159 : Forces 13 101 13 [1,3,0,5,8,11,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286160 : Forces 13 101 13 [1,3,12,5,8,11,6,0,10,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step413091 : Forces 13 101 15 [1,3,0,5,8,11,6,12,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413092 : Forces 13 101 15 [1,3,14,5,8,11,6,12,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step413093 : Forces 13 101 15 [1,3,0,5,8,11,6,12,10,14,7,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step366894 : Forces 13 101 14 [1,3,0,5,8,11,6,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step413091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286161 : Forces 13 101 13 [1,3,0,5,8,11,6,12,10,0,7,2] [] Required := by
  refine advance 3 5 ?_ step366894
  decide +kernel

theorem step286162 : Forces 13 101 13 [1,3,0,5,8,11,6,0,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step196803 : Forces 13 101 12 [1,3,0,5,8,11,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step286159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286161⟩, True.intro⟩, step286162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286163 : Forces 13 101 13 [1,3,0,5,8,0,6,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286164 : Forces 13 101 13 [1,3,12,5,8,0,6,11,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step413094 : Forces 13 101 15 [1,3,0,5,8,12,6,11,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413095 : Forces 13 101 15 [1,3,14,5,8,12,6,11,10,0,7,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step413096 : Forces 13 101 15 [1,3,0,5,8,12,6,11,10,14,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step366895 : Forces 13 101 14 [1,3,0,5,8,12,6,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step413094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286165 : Forces 13 101 13 [1,3,0,5,8,12,6,11,10,0,7,2] [] Required := by
  refine advance 3 5 ?_ step366895
  decide +kernel

theorem step286166 : Forces 13 101 13 [1,3,0,5,8,0,6,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step196804 : Forces 13 101 12 [1,3,0,5,8,0,6,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step286163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286164⟩, True.intro⟩, True.intro⟩, step286165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286167 : Forces 13 101 13 [1,3,0,5,8,0,6,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286168 : Forces 13 101 13 [1,3,12,5,8,0,6,0,10,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286169 : Forces 13 101 13 [1,3,0,5,8,12,6,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step286170 : Forces 13 101 13 [1,3,0,5,8,0,6,12,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step196805 : Forces 13 101 12 [1,3,0,5,8,0,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step286167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286168⟩, True.intro⟩, True.intro⟩, step286169⟩, True.intro⟩, step286170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123223 : Forces 13 101 11 [1,3,0,5,8,0,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step196801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196802⟩, True.intro⟩, True.intro⟩, step196803⟩, True.intro⟩, step196804⟩, True.intro⟩, step196805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196806 : Forces 13 101 12 [1,3,0,5,8,0,6,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step196807 : Forces 13 101 12 [1,3,11,5,8,0,6,0,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step196808 : Forces 13 101 12 [1,3,0,5,8,11,6,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step196809 : Forces 13 101 12 [1,3,0,5,8,0,6,11,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step286171 : Forces 13 101 13 [1,3,0,5,8,0,6,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286172 : Forces 13 101 13 [1,3,12,5,8,0,6,0,11,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step413097 : Forces 13 101 15 [1,3,0,5,8,12,6,0,11,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step413098 : Forces 13 101 15 [1,3,14,5,8,12,6,0,11,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413099 : Forces 13 101 15 [1,3,0,5,8,12,6,14,11,10,7,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step366896 : Forces 13 101 14 [1,3,0,5,8,12,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step413097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286173 : Forces 13 101 13 [1,3,0,5,8,12,6,0,11,10,7,2] [] Required := by
  refine advance 3 5 ?_ step366896
  decide +kernel

theorem step413100 : Forces 13 101 15 [1,3,0,5,8,0,6,12,11,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413101 : Forces 13 101 15 [1,3,14,5,8,0,6,12,11,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413102 : Forces 13 101 15 [1,3,0,5,8,14,6,12,11,10,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step366897 : Forces 13 101 14 [1,3,0,5,8,0,6,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step413100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413101⟩, True.intro⟩, True.intro⟩, step413102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286174 : Forces 13 101 13 [1,3,0,5,8,0,6,12,11,10,7,2] [] Required := by
  refine advance 3 5 ?_ step366897
  decide +kernel

theorem step196810 : Forces 13 101 12 [1,3,0,5,8,0,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step286171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286172⟩, True.intro⟩, True.intro⟩, step286173⟩, True.intro⟩, step286174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123224 : Forces 13 101 11 [1,3,0,5,8,0,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step196806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196807⟩, True.intro⟩, True.intro⟩, step196808⟩, True.intro⟩, step196809⟩, step196810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67371 : Forces 13 101 10 [1,3,0,5,8,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step123219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123220⟩, True.intro⟩, True.intro⟩, step123221⟩, True.intro⟩, step123222⟩, step123223⟩, step123224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31774 : Forces 13 101 9 [1,3,0,5,8,0,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67371
  decide +kernel

theorem step123225 : Forces 13 101 11 [1,3,0,5,0,8,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step123226 : Forces 13 101 11 [1,3,10,5,0,8,6,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step196811 : Forces 13 101 12 [1,3,0,5,10,8,6,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step196812 : Forces 13 101 12 [1,3,11,5,10,8,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step286175 : Forces 13 101 13 [1,3,0,5,10,8,6,11,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step286176 : Forces 13 101 13 [1,3,12,5,10,8,6,11,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step286177 : Forces 13 101 13 [1,3,0,5,10,8,6,11,12,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step366898 : Forces 13 101 14 [1,3,0,5,10,8,6,11,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step366899 : Forces 13 101 14 [1,3,13,5,10,8,6,11,0,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366900 : Forces 13 101 14 [1,3,0,5,10,8,6,11,13,12,7,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step286178 : Forces 13 101 13 [1,3,0,5,10,8,6,11,0,12,7,2] [] Required := by
  refine splitGap ?_ step366898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196813 : Forces 13 101 12 [1,3,0,5,10,8,6,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step286175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286177⟩, step286178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286179 : Forces 13 101 13 [1,3,0,5,10,8,6,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286180 : Forces 13 101 13 [1,3,12,5,10,8,6,0,11,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step286181 : Forces 13 101 13 [1,3,0,5,10,8,6,12,11,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step286182 : Forces 13 101 13 [1,3,0,5,10,8,6,0,11,12,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step196814 : Forces 13 101 12 [1,3,0,5,10,8,6,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step286179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286181⟩, True.intro⟩, step286182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196815 : Forces 13 101 12 [1,3,0,5,10,8,6,0,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step123227 : Forces 13 101 11 [1,3,0,5,10,8,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step196811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196813⟩, step196814⟩, step196815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196816 : Forces 13 101 12 [1,3,0,5,0,8,6,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step196817 : Forces 13 101 12 [1,3,11,5,0,8,6,10,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step196818 : Forces 13 101 12 [1,3,0,5,11,8,6,10,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step286183 : Forces 13 101 13 [1,3,0,5,0,8,6,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286184 : Forces 13 101 13 [1,3,12,5,0,8,6,10,11,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step366901 : Forces 13 101 14 [1,3,0,5,12,8,6,10,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366902 : Forces 13 101 14 [1,3,13,5,12,8,6,10,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step366903 : Forces 13 101 14 [1,3,0,5,12,8,6,10,11,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step286185 : Forces 13 101 13 [1,3,0,5,12,8,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step366901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286186 : Forces 13 101 13 [1,3,0,5,0,8,6,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step196819 : Forces 13 101 12 [1,3,0,5,0,8,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step286183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286184⟩, True.intro⟩, step286185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286187 : Forces 13 101 13 [1,3,0,5,0,8,6,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286188 : Forces 13 101 13 [1,3,12,5,0,8,6,10,0,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286189 : Forces 13 101 13 [1,3,0,5,12,8,6,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step366904 : Forces 13 101 14 [1,3,0,5,0,8,6,10,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step366905 : Forces 13 101 14 [1,3,13,5,0,8,6,10,12,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step366906 : Forces 13 101 14 [1,3,0,5,13,8,6,10,12,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step286190 : Forces 13 101 13 [1,3,0,5,0,8,6,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step366904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366905⟩, True.intro⟩, step366906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196820 : Forces 13 101 12 [1,3,0,5,0,8,6,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step286187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286188⟩, True.intro⟩, step286189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123228 : Forces 13 101 11 [1,3,0,5,0,8,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step196816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196817⟩, True.intro⟩, step196818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196819⟩, step196820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196821 : Forces 13 101 12 [1,3,0,5,0,8,6,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step196822 : Forces 13 101 12 [1,3,11,5,0,8,6,0,10,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step286191 : Forces 13 101 13 [1,3,0,5,11,8,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286192 : Forces 13 101 13 [1,3,12,5,11,8,6,0,10,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step366907 : Forces 13 101 14 [1,3,0,5,11,8,6,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366908 : Forces 13 101 14 [1,3,13,5,11,8,6,12,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step366909 : Forces 13 101 14 [1,3,0,5,11,8,6,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step286193 : Forces 13 101 13 [1,3,0,5,11,8,6,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step366907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286194 : Forces 13 101 13 [1,3,0,5,11,8,6,0,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step196823 : Forces 13 101 12 [1,3,0,5,11,8,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step286191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286193⟩, True.intro⟩, step286194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286195 : Forces 13 101 13 [1,3,0,5,0,8,6,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286196 : Forces 13 101 13 [1,3,12,5,0,8,6,11,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step286197 : Forces 13 101 13 [1,3,0,5,12,8,6,11,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step286198 : Forces 13 101 13 [1,3,0,5,0,8,6,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step196824 : Forces 13 101 12 [1,3,0,5,0,8,6,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step286195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286196⟩, True.intro⟩, step286197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286199 : Forces 13 101 13 [1,3,0,5,0,8,6,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286200 : Forces 13 101 13 [1,3,12,5,0,8,6,0,10,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286201 : Forces 13 101 13 [1,3,0,5,12,8,6,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step286202 : Forces 13 101 13 [1,3,0,5,0,8,6,12,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step196825 : Forces 13 101 12 [1,3,0,5,0,8,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step286199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286200⟩, True.intro⟩, step286201⟩, True.intro⟩, True.intro⟩, step286202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123229 : Forces 13 101 11 [1,3,0,5,0,8,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step196821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196822⟩, True.intro⟩, step196823⟩, True.intro⟩, True.intro⟩, step196824⟩, True.intro⟩, step196825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196826 : Forces 13 101 12 [1,3,0,5,0,8,6,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step196827 : Forces 13 101 12 [1,3,11,5,0,8,6,0,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step196828 : Forces 13 101 12 [1,3,0,5,11,8,6,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step196829 : Forces 13 101 12 [1,3,0,5,0,8,6,11,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step286203 : Forces 13 101 13 [1,3,0,5,0,8,6,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286204 : Forces 13 101 13 [1,3,12,5,0,8,6,0,11,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286205 : Forces 13 101 13 [1,3,0,5,12,8,6,0,11,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step366910 : Forces 13 101 14 [1,3,0,5,0,8,6,12,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step366911 : Forces 13 101 14 [1,3,13,5,0,8,6,12,11,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step366912 : Forces 13 101 14 [1,3,0,5,13,8,6,12,11,10,7,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step286206 : Forces 13 101 13 [1,3,0,5,0,8,6,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step366910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366911⟩, True.intro⟩, step366912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196830 : Forces 13 101 12 [1,3,0,5,0,8,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step286203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286204⟩, True.intro⟩, step286205⟩, True.intro⟩, True.intro⟩, step286206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123230 : Forces 13 101 11 [1,3,0,5,0,8,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step196826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196827⟩, True.intro⟩, step196828⟩, True.intro⟩, True.intro⟩, step196829⟩, step196830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67372 : Forces 13 101 10 [1,3,0,5,0,8,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step123225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123226⟩, True.intro⟩, step123227⟩, True.intro⟩, True.intro⟩, step123228⟩, step123229⟩, step123230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31775 : Forces 13 101 9 [1,3,0,5,0,8,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67372
  decide +kernel

theorem step123231 : Forces 13 101 11 [1,3,0,5,0,0,6,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step123232 : Forces 13 101 11 [1,3,10,5,0,0,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step196831 : Forces 13 101 12 [1,3,0,5,10,0,6,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step196832 : Forces 13 101 12 [1,3,11,5,10,0,6,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step286207 : Forces 13 101 13 [1,3,0,5,10,11,6,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step286208 : Forces 13 101 13 [1,3,12,5,10,11,6,8,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step286209 : Forces 13 101 13 [1,3,0,5,10,11,6,8,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step286210 : Forces 13 101 13 [1,3,0,5,10,11,6,8,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step196833 : Forces 13 101 12 [1,3,0,5,10,11,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step286207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286209⟩, step286210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286211 : Forces 13 101 13 [1,3,0,5,10,0,6,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286212 : Forces 13 101 13 [1,3,12,5,10,0,6,8,11,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step366913 : Forces 13 101 14 [1,3,0,5,10,12,6,8,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366914 : Forces 13 101 14 [1,3,13,5,10,12,6,8,11,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step366915 : Forces 13 101 14 [1,3,0,5,10,12,6,8,11,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step286213 : Forces 13 101 13 [1,3,0,5,10,12,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step366913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286214 : Forces 13 101 13 [1,3,0,5,10,0,6,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196834 : Forces 13 101 12 [1,3,0,5,10,0,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step286211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286212⟩, True.intro⟩, True.intro⟩, step286213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286215 : Forces 13 101 13 [1,3,0,5,10,0,6,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286216 : Forces 13 101 13 [1,3,12,5,10,0,6,8,0,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286217 : Forces 13 101 13 [1,3,0,5,10,12,6,8,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step286218 : Forces 13 101 13 [1,3,0,5,10,0,6,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step196835 : Forces 13 101 12 [1,3,0,5,10,0,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step286215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286216⟩, True.intro⟩, True.intro⟩, step286217⟩, True.intro⟩, True.intro⟩, step286218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123233 : Forces 13 101 11 [1,3,0,5,10,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step196831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196832⟩, True.intro⟩, True.intro⟩, step196833⟩, True.intro⟩, True.intro⟩, step196834⟩, step196835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196836 : Forces 13 101 12 [1,3,0,5,0,10,6,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step196837 : Forces 13 101 12 [1,3,11,5,0,10,6,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step196838 : Forces 13 101 12 [1,3,0,5,11,10,6,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step286219 : Forces 13 101 13 [1,3,0,5,0,10,6,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286220 : Forces 13 101 13 [1,3,12,5,0,10,6,8,11,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step366916 : Forces 13 101 14 [1,3,0,5,12,10,6,8,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366917 : Forces 13 101 14 [1,3,13,5,12,10,6,8,11,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step366918 : Forces 13 101 14 [1,3,0,5,12,10,6,8,11,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step286221 : Forces 13 101 13 [1,3,0,5,12,10,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step366916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286222 : Forces 13 101 13 [1,3,0,5,0,10,6,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196839 : Forces 13 101 12 [1,3,0,5,0,10,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step286219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286220⟩, True.intro⟩, step286221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286223 : Forces 13 101 13 [1,3,0,5,0,10,6,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286224 : Forces 13 101 13 [1,3,12,5,0,10,6,8,0,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step366919 : Forces 13 101 14 [1,3,0,5,12,10,6,8,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step366920 : Forces 13 101 14 [1,3,13,5,12,10,6,8,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step366921 : Forces 13 101 14 [1,3,0,5,12,10,6,8,13,11,7,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step286225 : Forces 13 101 13 [1,3,0,5,12,10,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step366919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286226 : Forces 13 101 13 [1,3,0,5,0,10,6,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step196840 : Forces 13 101 12 [1,3,0,5,0,10,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step286223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286224⟩, True.intro⟩, step286225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123234 : Forces 13 101 11 [1,3,0,5,0,10,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step196836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196837⟩, True.intro⟩, step196838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196839⟩, step196840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196841 : Forces 13 101 12 [1,3,0,5,0,0,6,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step196842 : Forces 13 101 12 [1,3,11,5,0,0,6,8,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step286227 : Forces 13 101 13 [1,3,0,5,11,0,6,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286228 : Forces 13 101 13 [1,3,12,5,11,0,6,8,10,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step286229 : Forces 13 101 13 [1,3,0,5,11,12,6,8,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step366922 : Forces 13 101 14 [1,3,0,5,11,0,6,8,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step366923 : Forces 13 101 14 [1,3,13,5,11,0,6,8,10,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366924 : Forces 13 101 14 [1,3,0,5,11,13,6,8,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step286230 : Forces 13 101 13 [1,3,0,5,11,0,6,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step366922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366923⟩, True.intro⟩, True.intro⟩, step366924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196843 : Forces 13 101 12 [1,3,0,5,11,0,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step286227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286228⟩, True.intro⟩, True.intro⟩, step286229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286231 : Forces 13 101 13 [1,3,0,5,0,11,6,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286232 : Forces 13 101 13 [1,3,12,5,0,11,6,8,10,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step286233 : Forces 13 101 13 [1,3,0,5,12,11,6,8,10,0,7,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step366925 : Forces 13 101 14 [1,3,0,5,0,11,6,8,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step366926 : Forces 13 101 14 [1,3,13,5,0,11,6,8,10,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366927 : Forces 13 101 14 [1,3,0,5,13,11,6,8,10,12,7,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step286234 : Forces 13 101 13 [1,3,0,5,0,11,6,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step366925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366926⟩, True.intro⟩, step366927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196844 : Forces 13 101 12 [1,3,0,5,0,11,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step286231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286232⟩, True.intro⟩, step286233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196845 : Forces 13 101 12 [1,3,0,5,0,0,6,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step123235 : Forces 13 101 11 [1,3,0,5,0,0,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step196841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196842⟩, True.intro⟩, step196843⟩, step196844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196846 : Forces 13 101 12 [1,3,0,5,0,0,6,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step196847 : Forces 13 101 12 [1,3,11,5,0,0,6,8,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step286235 : Forces 13 101 13 [1,3,0,5,11,0,6,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286236 : Forces 13 101 13 [1,3,12,5,11,0,6,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step366928 : Forces 13 101 14 [1,3,0,5,11,12,6,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step366929 : Forces 13 101 14 [1,3,13,5,11,12,6,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step366930 : Forces 13 101 14 [1,3,0,5,11,12,6,8,13,10,7,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step286237 : Forces 13 101 13 [1,3,0,5,11,12,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step366928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366931 : Forces 13 101 14 [1,3,0,5,11,0,6,8,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step366932 : Forces 13 101 14 [1,3,13,5,11,0,6,8,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step366933 : Forces 13 101 14 [1,3,0,5,11,13,6,8,12,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step286238 : Forces 13 101 13 [1,3,0,5,11,0,6,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step366931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366932⟩, True.intro⟩, True.intro⟩, step366933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196848 : Forces 13 101 12 [1,3,0,5,11,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step286235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286236⟩, True.intro⟩, True.intro⟩, step286237⟩, True.intro⟩, True.intro⟩, step286238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196849 : Forces 13 101 12 [1,3,0,5,0,11,6,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step196850 : Forces 13 101 12 [1,3,0,5,0,0,6,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step123236 : Forces 13 101 11 [1,3,0,5,0,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step196846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196847⟩, True.intro⟩, step196848⟩, step196849⟩, True.intro⟩, True.intro⟩, step196850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67373 : Forces 13 101 10 [1,3,0,5,0,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step123231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123232⟩, True.intro⟩, step123233⟩, step123234⟩, True.intro⟩, True.intro⟩, step123235⟩, step123236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31776 : Forces 13 101 9 [1,3,0,5,0,0,6,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67373
  decide +kernel

theorem step123237 : Forces 13 101 11 [1,3,0,5,0,0,6,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step123238 : Forces 13 101 11 [1,3,10,5,0,0,6,0,8,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step196851 : Forces 13 101 12 [1,3,0,5,10,0,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step196852 : Forces 13 101 12 [1,3,11,5,10,0,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step286239 : Forces 13 101 13 [1,3,0,5,10,11,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286240 : Forces 13 101 13 [1,3,12,5,10,11,6,0,8,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step286241 : Forces 13 101 13 [1,3,0,5,10,11,6,12,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step286242 : Forces 13 101 13 [1,3,0,5,10,11,6,0,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step196853 : Forces 13 101 12 [1,3,0,5,10,11,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step286239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286241⟩, True.intro⟩, step286242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286243 : Forces 13 101 13 [1,3,0,5,10,0,6,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286244 : Forces 13 101 13 [1,3,12,5,10,0,6,11,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step366934 : Forces 13 101 14 [1,3,0,5,10,12,6,11,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366935 : Forces 13 101 14 [1,3,13,5,10,12,6,11,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step366936 : Forces 13 101 14 [1,3,0,5,10,12,6,11,8,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step286245 : Forces 13 101 13 [1,3,0,5,10,12,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step366934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286246 : Forces 13 101 13 [1,3,0,5,10,0,6,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196854 : Forces 13 101 12 [1,3,0,5,10,0,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step286243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286244⟩, True.intro⟩, True.intro⟩, step286245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286247 : Forces 13 101 13 [1,3,0,5,10,0,6,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286248 : Forces 13 101 13 [1,3,12,5,10,0,6,0,8,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286249 : Forces 13 101 13 [1,3,0,5,10,12,6,0,8,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step286250 : Forces 13 101 13 [1,3,0,5,10,0,6,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step196855 : Forces 13 101 12 [1,3,0,5,10,0,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step286247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286248⟩, True.intro⟩, True.intro⟩, step286249⟩, True.intro⟩, step286250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123239 : Forces 13 101 11 [1,3,0,5,10,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step196851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196852⟩, True.intro⟩, True.intro⟩, step196853⟩, True.intro⟩, step196854⟩, True.intro⟩, step196855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196856 : Forces 13 101 12 [1,3,0,5,0,10,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step196857 : Forces 13 101 12 [1,3,11,5,0,10,6,0,8,0,7,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step196858 : Forces 13 101 12 [1,3,0,5,11,10,6,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step286251 : Forces 13 101 13 [1,3,0,5,0,10,6,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286252 : Forces 13 101 13 [1,3,12,5,0,10,6,11,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step286253 : Forces 13 101 13 [1,3,0,5,12,10,6,11,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step286254 : Forces 13 101 13 [1,3,0,5,0,10,6,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196859 : Forces 13 101 12 [1,3,0,5,0,10,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step286251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286252⟩, True.intro⟩, step286253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286255 : Forces 13 101 13 [1,3,0,5,0,10,6,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286256 : Forces 13 101 13 [1,3,12,5,0,10,6,0,8,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286257 : Forces 13 101 13 [1,3,0,5,12,10,6,0,8,11,7,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step286258 : Forces 13 101 13 [1,3,0,5,0,10,6,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step196860 : Forces 13 101 12 [1,3,0,5,0,10,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step286255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286256⟩, True.intro⟩, step286257⟩, True.intro⟩, True.intro⟩, step286258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123240 : Forces 13 101 11 [1,3,0,5,0,10,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step196856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196857⟩, True.intro⟩, step196858⟩, True.intro⟩, True.intro⟩, step196859⟩, True.intro⟩, step196860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196861 : Forces 13 101 12 [1,3,0,5,0,0,6,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step196862 : Forces 13 101 12 [1,3,11,5,0,0,6,10,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step196863 : Forces 13 101 12 [1,3,0,5,11,0,6,10,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step286259 : Forces 13 101 13 [1,3,0,5,0,11,6,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286260 : Forces 13 101 13 [1,3,12,5,0,11,6,10,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step286261 : Forces 13 101 13 [1,3,0,5,12,11,6,10,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step286262 : Forces 13 101 13 [1,3,0,5,0,11,6,10,8,12,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step196864 : Forces 13 101 12 [1,3,0,5,0,11,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step286259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286260⟩, True.intro⟩, step286261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196865 : Forces 13 101 12 [1,3,0,5,0,0,6,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step123241 : Forces 13 101 11 [1,3,0,5,0,0,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step196861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196862⟩, True.intro⟩, step196863⟩, step196864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196866 : Forces 13 101 12 [1,3,0,5,0,0,6,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step196867 : Forces 13 101 12 [1,3,11,5,0,0,6,0,8,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step286263 : Forces 13 101 13 [1,3,0,5,11,0,6,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286264 : Forces 13 101 13 [1,3,12,5,11,0,6,0,8,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286265 : Forces 13 101 13 [1,3,0,5,11,12,6,0,8,10,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step286266 : Forces 13 101 13 [1,3,0,5,11,0,6,12,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step196868 : Forces 13 101 12 [1,3,0,5,11,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step286263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286264⟩, True.intro⟩, True.intro⟩, step286265⟩, True.intro⟩, step286266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196869 : Forces 13 101 12 [1,3,0,5,0,11,6,0,8,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step196870 : Forces 13 101 12 [1,3,0,5,0,0,6,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step123242 : Forces 13 101 11 [1,3,0,5,0,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step196866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196867⟩, True.intro⟩, step196868⟩, step196869⟩, True.intro⟩, step196870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67374 : Forces 13 101 10 [1,3,0,5,0,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step123237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123238⟩, True.intro⟩, step123239⟩, step123240⟩, True.intro⟩, step123241⟩, True.intro⟩, step123242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31777 : Forces 13 101 9 [1,3,0,5,0,0,6,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67374
  decide +kernel

theorem step123243 : Forces 13 101 11 [1,3,0,5,0,0,6,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step123244 : Forces 13 101 11 [1,3,10,5,0,0,6,0,0,8,7,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123245 : Forces 13 101 11 [1,3,0,5,10,0,6,0,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step196871 : Forces 13 101 12 [1,3,0,5,0,10,6,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step196872 : Forces 13 101 12 [1,3,11,5,0,10,6,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step196873 : Forces 13 101 12 [1,3,0,5,11,10,6,0,0,8,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step196874 : Forces 13 101 12 [1,3,0,5,0,10,6,11,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step286267 : Forces 13 101 13 [1,3,0,5,0,10,6,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286268 : Forces 13 101 13 [1,3,12,5,0,10,6,0,11,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step286269 : Forces 13 101 13 [1,3,0,5,12,10,6,0,11,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step286270 : Forces 13 101 13 [1,3,0,5,0,10,6,12,11,8,7,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step196875 : Forces 13 101 12 [1,3,0,5,0,10,6,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step286267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286268⟩, True.intro⟩, step286269⟩, True.intro⟩, True.intro⟩, step286270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123246 : Forces 13 101 11 [1,3,0,5,0,10,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step196871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196872⟩, True.intro⟩, step196873⟩, True.intro⟩, True.intro⟩, step196874⟩, step196875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196876 : Forces 13 101 12 [1,3,0,5,0,0,6,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step196877 : Forces 13 101 12 [1,3,11,5,0,0,6,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step196878 : Forces 13 101 12 [1,3,0,5,11,0,6,10,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step196879 : Forces 13 101 12 [1,3,0,5,0,11,6,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step286271 : Forces 13 101 13 [1,3,0,5,0,0,6,10,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step286272 : Forces 13 101 13 [1,3,12,5,0,0,6,10,11,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step286273 : Forces 13 101 13 [1,3,0,5,12,0,6,10,11,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step286274 : Forces 13 101 13 [1,3,0,5,0,12,6,10,11,8,7,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step196880 : Forces 13 101 12 [1,3,0,5,0,0,6,10,11,8,7,2] [] Required := by
  refine splitGap ?_ step286271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286272⟩, True.intro⟩, step286273⟩, step286274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123247 : Forces 13 101 11 [1,3,0,5,0,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step196876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196877⟩, True.intro⟩, step196878⟩, step196879⟩, True.intro⟩, True.intro⟩, step196880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196881 : Forces 13 101 12 [1,3,0,5,0,0,6,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step196882 : Forces 13 101 12 [1,3,11,5,0,0,6,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step286275 : Forces 13 101 13 [1,3,0,5,11,0,6,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286276 : Forces 13 101 13 [1,3,12,5,11,0,6,0,10,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step286277 : Forces 13 101 13 [1,3,0,5,11,12,6,0,10,8,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step286278 : Forces 13 101 13 [1,3,0,5,11,0,6,12,10,8,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step196883 : Forces 13 101 12 [1,3,0,5,11,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step286275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286276⟩, True.intro⟩, True.intro⟩, step286277⟩, True.intro⟩, step286278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196884 : Forces 13 101 12 [1,3,0,5,0,11,6,0,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196885 : Forces 13 101 12 [1,3,0,5,0,0,6,11,10,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step123248 : Forces 13 101 11 [1,3,0,5,0,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step196881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196882⟩, True.intro⟩, step196883⟩, step196884⟩, True.intro⟩, step196885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67375 : Forces 13 101 10 [1,3,0,5,0,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step123243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123244⟩, True.intro⟩, step123245⟩, step123246⟩, True.intro⟩, step123247⟩, step123248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31778 : Forces 13 101 9 [1,3,0,5,0,0,6,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step67375
  decide +kernel

theorem step14354 : Forces 13 101 8 [1,3,0,5,0,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step31772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31773⟩, True.intro⟩, step31774⟩, step31775⟩, True.intro⟩, step31776⟩, step31777⟩, step31778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14355 : Forces 13 101 8 [1,3,0,5,0,0,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step14356 : Forces 13 101 8 [1,3,7,5,0,0,0,6,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0xcb2c9894154d118a40c51862882942),(171,p 0xcb2c9894134d118a40c51862882942),(251,p 0xcb2c94941344f14a40a51852882942),(164,p 0x6596494a09a278a520528c2944),(178,p 0x1965525282689e2948),(105,p 0x1965525282289a2948),(171,p 0x6595494a08a2314a),(181,p 0x6595494a089e314a),(101,p 0x6594c94a089e314a),(4,p 0x196494a489e314a),(177,p 0x195c94a489e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

end Pure13L101
