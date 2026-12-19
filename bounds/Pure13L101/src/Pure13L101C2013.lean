import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96983 : Forces 13 101 10 [3,1,0,8,0,0,6,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step96984 : Forces 13 101 10 [3,1,9,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step162360 : Forces 13 101 11 [3,1,0,8,9,0,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step162361 : Forces 13 101 11 [3,1,10,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step248129 : Forces 13 101 12 [3,1,0,8,9,10,6,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step248130 : Forces 13 101 12 [3,1,11,8,9,10,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step248131 : Forces 13 101 12 [3,1,0,8,9,10,6,11,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step344897 : Forces 13 101 13 [3,1,0,8,9,10,6,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344898 : Forces 13 101 13 [3,1,12,8,9,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step401935 : Forces 13 101 14 [3,1,0,8,9,10,6,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401936 : Forces 13 101 14 [3,1,13,8,9,10,6,12,11,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step401937 : Forces 13 101 14 [3,1,0,8,9,10,6,12,11,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step344899 : Forces 13 101 13 [3,1,0,8,9,10,6,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step401935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344900 : Forces 13 101 13 [3,1,0,8,9,10,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248132 : Forces 13 101 12 [3,1,0,8,9,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step344897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344899⟩, True.intro⟩, step344900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248133 : Forces 13 101 12 [3,1,0,8,9,10,6,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162362 : Forces 13 101 11 [3,1,0,8,9,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step248129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248131⟩, step248132⟩, step248133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248134 : Forces 13 101 12 [3,1,0,8,9,0,6,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step248135 : Forces 13 101 12 [3,1,11,8,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x195ca4a04a4e4473143188)] ?_
  decide +kernel

theorem step248136 : Forces 13 101 12 [3,1,0,8,9,11,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step344901 : Forces 13 101 13 [3,1,0,8,9,0,6,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step344902 : Forces 13 101 13 [3,1,12,8,9,0,6,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step344903 : Forces 13 101 13 [3,1,0,8,9,12,6,10,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step344904 : Forces 13 101 13 [3,1,0,8,9,0,6,10,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step248137 : Forces 13 101 12 [3,1,0,8,9,0,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step344901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344902⟩, True.intro⟩, True.intro⟩, step344903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248138 : Forces 13 101 12 [3,1,0,8,9,0,6,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162363 : Forces 13 101 11 [3,1,0,8,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step248134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248135⟩, True.intro⟩, True.intro⟩, step248136⟩, True.intro⟩, True.intro⟩, step248137⟩, step248138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248139 : Forces 13 101 12 [3,1,0,8,9,0,6,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step248140 : Forces 13 101 12 [3,1,11,8,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step248141 : Forces 13 101 12 [3,1,0,8,9,11,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step248142 : Forces 13 101 12 [3,1,0,8,9,0,6,11,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step344905 : Forces 13 101 13 [3,1,0,8,9,0,6,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step344906 : Forces 13 101 13 [3,1,12,8,9,0,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344907 : Forces 13 101 13 [3,1,0,8,9,12,6,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step344908 : Forces 13 101 13 [3,1,0,8,9,0,6,12,10,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step248143 : Forces 13 101 12 [3,1,0,8,9,0,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step344905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344906⟩, True.intro⟩, True.intro⟩, step344907⟩, True.intro⟩, step344908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162364 : Forces 13 101 11 [3,1,0,8,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step248139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248140⟩, True.intro⟩, True.intro⟩, step248141⟩, True.intro⟩, step248142⟩, True.intro⟩, step248143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162365 : Forces 13 101 11 [3,1,0,8,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step96985 : Forces 13 101 10 [3,1,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162361⟩, True.intro⟩, True.intro⟩, step162362⟩, True.intro⟩, step162363⟩, step162364⟩, step162365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162366 : Forces 13 101 11 [3,1,0,8,0,9,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step162367 : Forces 13 101 11 [3,1,10,8,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step248144 : Forces 13 101 12 [3,1,0,8,10,9,6,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step248145 : Forces 13 101 12 [3,1,11,8,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step344909 : Forces 13 101 13 [3,1,0,8,10,9,6,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344910 : Forces 13 101 13 [3,1,12,8,10,9,6,11,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step401938 : Forces 13 101 14 [3,1,0,8,10,9,6,11,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401939 : Forces 13 101 14 [3,1,13,8,10,9,6,11,12,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step401940 : Forces 13 101 14 [3,1,0,8,10,9,6,11,12,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step344911 : Forces 13 101 13 [3,1,0,8,10,9,6,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step401938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344912 : Forces 13 101 13 [3,1,0,8,10,9,6,11,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248146 : Forces 13 101 12 [3,1,0,8,10,9,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step344909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344911⟩, step344912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344913 : Forces 13 101 13 [3,1,0,8,10,9,6,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344914 : Forces 13 101 13 [3,1,12,8,10,9,6,0,11,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step344915 : Forces 13 101 13 [3,1,0,8,10,9,6,12,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step344916 : Forces 13 101 13 [3,1,0,8,10,9,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248147 : Forces 13 101 12 [3,1,0,8,10,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step344913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344915⟩, True.intro⟩, step344916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248148 : Forces 13 101 12 [3,1,0,8,10,9,6,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162368 : Forces 13 101 11 [3,1,0,8,10,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step248144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248146⟩, step248147⟩, step248148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248149 : Forces 13 101 12 [3,1,0,8,0,9,6,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step248150 : Forces 13 101 12 [3,1,11,8,0,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step344917 : Forces 13 101 13 [3,1,0,8,11,9,6,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344918 : Forces 13 101 13 [3,1,12,8,11,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step344919 : Forces 13 101 13 [3,1,0,8,11,9,6,10,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344920 : Forces 13 101 13 [3,1,0,8,11,9,6,10,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248151 : Forces 13 101 12 [3,1,0,8,11,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step344917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344919⟩, step344920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344921 : Forces 13 101 13 [3,1,0,8,0,9,6,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344922 : Forces 13 101 13 [3,1,12,8,0,9,6,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step344923 : Forces 13 101 13 [3,1,0,8,12,9,6,10,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step401941 : Forces 13 101 14 [3,1,0,8,0,9,6,10,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401942 : Forces 13 101 14 [3,1,13,8,0,9,6,10,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401943 : Forces 13 101 14 [3,1,0,8,13,9,6,10,11,12,5,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step344924 : Forces 13 101 13 [3,1,0,8,0,9,6,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step401941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401942⟩, True.intro⟩, step401943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248152 : Forces 13 101 12 [3,1,0,8,0,9,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step344921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344922⟩, True.intro⟩, step344923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248153 : Forces 13 101 12 [3,1,0,8,0,9,6,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162369 : Forces 13 101 11 [3,1,0,8,0,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step248149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248150⟩, True.intro⟩, step248151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248152⟩, step248153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248154 : Forces 13 101 12 [3,1,0,8,0,9,6,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step248155 : Forces 13 101 12 [3,1,11,8,0,9,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step344925 : Forces 13 101 13 [3,1,0,8,11,9,6,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344926 : Forces 13 101 13 [3,1,12,8,11,9,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step344927 : Forces 13 101 13 [3,1,0,8,11,9,6,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344928 : Forces 13 101 13 [3,1,0,8,11,9,6,0,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248156 : Forces 13 101 12 [3,1,0,8,11,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step344925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344927⟩, True.intro⟩, step344928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344929 : Forces 13 101 13 [3,1,0,8,0,9,6,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344930 : Forces 13 101 13 [3,1,12,8,0,9,6,11,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step344931 : Forces 13 101 13 [3,1,0,8,12,9,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step344932 : Forces 13 101 13 [3,1,0,8,0,9,6,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248157 : Forces 13 101 12 [3,1,0,8,0,9,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step344929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344930⟩, True.intro⟩, step344931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344933 : Forces 13 101 13 [3,1,0,8,0,9,6,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step344934 : Forces 13 101 13 [3,1,12,8,0,9,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344935 : Forces 13 101 13 [3,1,0,8,12,9,6,0,10,11,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step344936 : Forces 13 101 13 [3,1,0,8,0,9,6,12,10,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step248158 : Forces 13 101 12 [3,1,0,8,0,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step344933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344934⟩, True.intro⟩, step344935⟩, True.intro⟩, True.intro⟩, step344936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162370 : Forces 13 101 11 [3,1,0,8,0,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step248154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248155⟩, True.intro⟩, step248156⟩, True.intro⟩, True.intro⟩, step248157⟩, True.intro⟩, step248158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162371 : Forces 13 101 11 [3,1,0,8,0,9,6,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step96986 : Forces 13 101 10 [3,1,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162367⟩, True.intro⟩, step162368⟩, True.intro⟩, True.intro⟩, step162369⟩, step162370⟩, step162371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162372 : Forces 13 101 11 [3,1,0,8,0,0,6,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step162373 : Forces 13 101 11 [3,1,10,8,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step248159 : Forces 13 101 12 [3,1,0,8,10,0,6,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step248160 : Forces 13 101 12 [3,1,11,8,10,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step344937 : Forces 13 101 13 [3,1,0,8,10,11,6,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344938 : Forces 13 101 13 [3,1,12,8,10,11,6,9,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step344939 : Forces 13 101 13 [3,1,0,8,10,11,6,9,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step344940 : Forces 13 101 13 [3,1,0,8,10,11,6,9,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step248161 : Forces 13 101 12 [3,1,0,8,10,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step344937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344939⟩, step344940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344941 : Forces 13 101 13 [3,1,0,8,10,0,6,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step344942 : Forces 13 101 13 [3,1,12,8,10,0,6,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step344943 : Forces 13 101 13 [3,1,0,8,10,12,6,9,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step401944 : Forces 13 101 14 [3,1,0,8,10,0,6,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401945 : Forces 13 101 14 [3,1,13,8,10,0,6,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401946 : Forces 13 101 14 [3,1,0,8,10,13,6,9,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step344944 : Forces 13 101 13 [3,1,0,8,10,0,6,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step401944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401945⟩, True.intro⟩, True.intro⟩, step401946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248162 : Forces 13 101 12 [3,1,0,8,10,0,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step344941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344942⟩, True.intro⟩, True.intro⟩, step344943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248163 : Forces 13 101 12 [3,1,0,8,10,0,6,9,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162374 : Forces 13 101 11 [3,1,0,8,10,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step248159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248160⟩, True.intro⟩, True.intro⟩, step248161⟩, True.intro⟩, True.intro⟩, step248162⟩, step248163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248164 : Forces 13 101 12 [3,1,0,8,0,10,6,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step248165 : Forces 13 101 12 [3,1,11,8,0,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step344945 : Forces 13 101 13 [3,1,0,8,11,10,6,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344946 : Forces 13 101 13 [3,1,12,8,11,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step344947 : Forces 13 101 13 [3,1,0,8,11,10,6,9,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step344948 : Forces 13 101 13 [3,1,0,8,11,10,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248166 : Forces 13 101 12 [3,1,0,8,11,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step344945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344947⟩, step344948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344949 : Forces 13 101 13 [3,1,0,8,0,10,6,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344950 : Forces 13 101 13 [3,1,12,8,0,10,6,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step344951 : Forces 13 101 13 [3,1,0,8,12,10,6,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step401947 : Forces 13 101 14 [3,1,0,8,0,10,6,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401948 : Forces 13 101 14 [3,1,13,8,0,10,6,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401949 : Forces 13 101 14 [3,1,0,8,13,10,6,9,11,12,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step344952 : Forces 13 101 13 [3,1,0,8,0,10,6,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step401947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401948⟩, True.intro⟩, step401949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248167 : Forces 13 101 12 [3,1,0,8,0,10,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step344949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344950⟩, True.intro⟩, step344951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248168 : Forces 13 101 12 [3,1,0,8,0,10,6,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162375 : Forces 13 101 11 [3,1,0,8,0,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step248164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248165⟩, True.intro⟩, step248166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248167⟩, step248168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248169 : Forces 13 101 12 [3,1,0,8,0,0,6,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step248170 : Forces 13 101 12 [3,1,11,8,0,0,6,9,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step248171 : Forces 13 101 12 [3,1,0,8,11,0,6,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step344953 : Forces 13 101 13 [3,1,0,8,0,11,6,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344954 : Forces 13 101 13 [3,1,12,8,0,11,6,9,10,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step401950 : Forces 13 101 14 [3,1,0,8,12,11,6,9,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401951 : Forces 13 101 14 [3,1,13,8,12,11,6,9,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step401952 : Forces 13 101 14 [3,1,0,8,12,11,6,9,10,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step344955 : Forces 13 101 13 [3,1,0,8,12,11,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step401950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344956 : Forces 13 101 13 [3,1,0,8,0,11,6,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step248172 : Forces 13 101 12 [3,1,0,8,0,11,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step344953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344954⟩, True.intro⟩, step344955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344957 : Forces 13 101 13 [3,1,0,8,0,0,6,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step344958 : Forces 13 101 13 [3,1,12,8,0,0,6,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344959 : Forces 13 101 13 [3,1,0,8,12,0,6,9,10,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step344960 : Forces 13 101 13 [3,1,0,8,0,12,6,9,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step248173 : Forces 13 101 12 [3,1,0,8,0,0,6,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step344957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344958⟩, True.intro⟩, step344959⟩, step344960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162376 : Forces 13 101 11 [3,1,0,8,0,0,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step248169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248170⟩, True.intro⟩, step248171⟩, step248172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162377 : Forces 13 101 11 [3,1,0,8,0,0,6,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step96987 : Forces 13 101 10 [3,1,0,8,0,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step162372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162373⟩, True.intro⟩, step162374⟩, step162375⟩, True.intro⟩, True.intro⟩, step162376⟩, step162377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162378 : Forces 13 101 11 [3,1,0,8,0,0,6,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step162379 : Forces 13 101 11 [3,1,10,8,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e4cf1ca40a51852882942),(833,p 0x3252924c941c79a2948)] ?_
  decide +kernel

theorem step248174 : Forces 13 101 12 [3,1,0,8,10,0,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step248175 : Forces 13 101 12 [3,1,11,8,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step344961 : Forces 13 101 13 [3,1,0,8,10,11,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344962 : Forces 13 101 13 [3,1,12,8,10,11,6,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step344963 : Forces 13 101 13 [3,1,0,8,10,11,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step344964 : Forces 13 101 13 [3,1,0,8,10,11,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step248176 : Forces 13 101 12 [3,1,0,8,10,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step344961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344963⟩, True.intro⟩, step344964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344965 : Forces 13 101 13 [3,1,0,8,10,0,6,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step344966 : Forces 13 101 13 [3,1,12,8,10,0,6,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step344967 : Forces 13 101 13 [3,1,0,8,10,12,6,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step344968 : Forces 13 101 13 [3,1,0,8,10,0,6,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248177 : Forces 13 101 12 [3,1,0,8,10,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step344965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344966⟩, True.intro⟩, True.intro⟩, step344967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248178 : Forces 13 101 12 [3,1,0,8,10,0,6,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162380 : Forces 13 101 11 [3,1,0,8,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step248174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248175⟩, True.intro⟩, True.intro⟩, step248176⟩, True.intro⟩, step248177⟩, True.intro⟩, step248178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248179 : Forces 13 101 12 [3,1,0,8,0,10,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step401953 : Forces 13 101 14 [3,1,11,8,0,10,6,0,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step401954 : Forces 13 101 14 [3,1,11,8,13,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step401955 : Forces 13 101 14 [3,1,11,8,0,10,6,13,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step401956 : Forces 13 101 14 [3,1,11,8,0,10,6,0,9,13,5,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step344969 : Forces 13 101 13 [3,1,11,8,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step401953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401954⟩, True.intro⟩, True.intro⟩, step401955⟩, True.intro⟩, step401956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248180 : Forces 13 101 12 [3,1,11,8,0,10,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344969
  decide +kernel

theorem step344970 : Forces 13 101 13 [3,1,0,8,11,10,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344971 : Forces 13 101 13 [3,1,12,8,11,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step344972 : Forces 13 101 13 [3,1,0,8,11,10,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step344973 : Forces 13 101 13 [3,1,0,8,11,10,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248181 : Forces 13 101 12 [3,1,0,8,11,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step344970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344972⟩, True.intro⟩, step344973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344974 : Forces 13 101 13 [3,1,0,8,0,10,6,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344975 : Forces 13 101 13 [3,1,12,8,0,10,6,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step344976 : Forces 13 101 13 [3,1,0,8,12,10,6,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step344977 : Forces 13 101 13 [3,1,0,8,0,10,6,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248182 : Forces 13 101 12 [3,1,0,8,0,10,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step344974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344975⟩, True.intro⟩, step344976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248183 : Forces 13 101 12 [3,1,0,8,0,10,6,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162381 : Forces 13 101 11 [3,1,0,8,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step248179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248180⟩, True.intro⟩, step248181⟩, True.intro⟩, True.intro⟩, step248182⟩, True.intro⟩, step248183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248184 : Forces 13 101 12 [3,1,0,8,0,0,6,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step248185 : Forces 13 101 12 [3,1,11,8,0,0,6,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step248186 : Forces 13 101 12 [3,1,0,8,11,0,6,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step344978 : Forces 13 101 13 [3,1,0,8,0,11,6,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344979 : Forces 13 101 13 [3,1,12,8,0,11,6,10,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step401957 : Forces 13 101 14 [3,1,0,8,12,11,6,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401958 : Forces 13 101 14 [3,1,13,8,12,11,6,10,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step401959 : Forces 13 101 14 [3,1,0,8,12,11,6,10,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step344980 : Forces 13 101 13 [3,1,0,8,12,11,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step401957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344981 : Forces 13 101 13 [3,1,0,8,0,11,6,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step248187 : Forces 13 101 12 [3,1,0,8,0,11,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step344978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344979⟩, True.intro⟩, step344980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248188 : Forces 13 101 12 [3,1,0,8,0,0,6,10,9,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162382 : Forces 13 101 11 [3,1,0,8,0,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step248184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248185⟩, True.intro⟩, step248186⟩, step248187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248189 : Forces 13 101 12 [3,1,0,8,0,0,6,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step248190 : Forces 13 101 12 [3,1,11,8,0,0,6,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step248191 : Forces 13 101 12 [3,1,0,8,11,0,6,0,9,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step248192 : Forces 13 101 12 [3,1,0,8,0,11,6,0,9,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step248193 : Forces 13 101 12 [3,1,0,8,0,0,6,11,9,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step162383 : Forces 13 101 11 [3,1,0,8,0,0,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step248189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248190⟩, True.intro⟩, step248191⟩, step248192⟩, True.intro⟩, step248193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96988 : Forces 13 101 10 [3,1,0,8,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step162378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162379⟩, True.intro⟩, step162380⟩, step162381⟩, True.intro⟩, step162382⟩, True.intro⟩, step162383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162384 : Forces 13 101 11 [3,1,0,8,0,0,6,0,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step162385 : Forces 13 101 11 [3,1,10,8,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step248194 : Forces 13 101 12 [3,1,0,8,10,0,6,0,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step248195 : Forces 13 101 12 [3,1,11,8,10,0,6,0,0,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x653250722398a),(1,p 0x553250722398a)] ?_
  decide +kernel

theorem step344982 : Forces 13 101 13 [3,1,0,8,10,11,6,0,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step344983 : Forces 13 101 13 [3,1,12,8,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344984 : Forces 13 101 13 [3,1,0,8,10,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step344985 : Forces 13 101 13 [3,1,0,8,10,11,6,0,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step248196 : Forces 13 101 12 [3,1,0,8,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step344982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344984⟩, step344985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344986 : Forces 13 101 13 [3,1,0,8,10,0,6,11,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step344987 : Forces 13 101 13 [3,1,12,8,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344988 : Forces 13 101 13 [3,1,0,8,10,12,6,11,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step401960 : Forces 13 101 14 [3,1,0,8,10,0,6,11,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401961 : Forces 13 101 14 [3,1,13,8,10,0,6,11,12,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401962 : Forces 13 101 14 [3,1,0,8,10,13,6,11,12,9,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step344989 : Forces 13 101 13 [3,1,0,8,10,0,6,11,12,9,5,2] [] Required := by
  refine splitGap ?_ step401960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401961⟩, True.intro⟩, True.intro⟩, step401962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248197 : Forces 13 101 12 [3,1,0,8,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step344986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344987⟩, True.intro⟩, True.intro⟩, step344988⟩, True.intro⟩, True.intro⟩, step344989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344990 : Forces 13 101 13 [3,1,0,8,10,0,6,0,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step344991 : Forces 13 101 13 [3,1,12,8,10,0,6,0,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344992 : Forces 13 101 13 [3,1,0,8,10,12,6,0,11,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step344993 : Forces 13 101 13 [3,1,0,8,10,0,6,12,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step248198 : Forces 13 101 12 [3,1,0,8,10,0,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step344990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344991⟩, True.intro⟩, True.intro⟩, step344992⟩, True.intro⟩, step344993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162386 : Forces 13 101 11 [3,1,0,8,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step248194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248195⟩, True.intro⟩, True.intro⟩, step248196⟩, True.intro⟩, step248197⟩, step248198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162387 : Forces 13 101 11 [3,1,0,8,0,10,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step162388 : Forces 13 101 11 [3,1,0,8,0,0,6,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step248199 : Forces 13 101 12 [3,1,0,8,0,0,6,0,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step248200 : Forces 13 101 12 [3,1,11,8,0,0,6,0,10,9,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step248201 : Forces 13 101 12 [3,1,0,8,11,0,6,0,10,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step344994 : Forces 13 101 13 [3,1,0,8,0,11,6,0,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step344995 : Forces 13 101 13 [3,1,12,8,0,11,6,0,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401963 : Forces 13 101 14 [3,1,0,8,12,11,6,0,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step401964 : Forces 13 101 14 [3,1,13,8,12,11,6,0,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401965 : Forces 13 101 14 [3,1,0,8,12,11,6,13,10,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step344996 : Forces 13 101 13 [3,1,0,8,12,11,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step401963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401966 : Forces 13 101 14 [3,1,0,8,0,11,6,12,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401967 : Forces 13 101 14 [3,1,13,8,0,11,6,12,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401968 : Forces 13 101 14 [3,1,0,8,13,11,6,12,10,9,5,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step344997 : Forces 13 101 13 [3,1,0,8,0,11,6,12,10,9,5,2] [] Required := by
  refine splitGap ?_ step401966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401967⟩, True.intro⟩, step401968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248202 : Forces 13 101 12 [3,1,0,8,0,11,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step344994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344995⟩, True.intro⟩, step344996⟩, True.intro⟩, True.intro⟩, step344997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344998 : Forces 13 101 13 [3,1,0,8,0,0,6,11,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step344999 : Forces 13 101 13 [3,1,12,8,0,0,6,11,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401969 : Forces 13 101 14 [3,1,0,8,12,0,6,11,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401970 : Forces 13 101 14 [3,1,13,8,12,0,6,11,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401971 : Forces 13 101 14 [3,1,0,8,12,13,6,11,10,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step345000 : Forces 13 101 13 [3,1,0,8,12,0,6,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step401969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401970⟩, True.intro⟩, True.intro⟩, step401971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401972 : Forces 13 101 14 [3,1,0,8,0,12,6,11,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401973 : Forces 13 101 14 [3,1,13,8,0,12,6,11,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401974 : Forces 13 101 14 [3,1,0,8,13,12,6,11,10,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step345001 : Forces 13 101 13 [3,1,0,8,0,12,6,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step401972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401973⟩, True.intro⟩, step401974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248203 : Forces 13 101 12 [3,1,0,8,0,0,6,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step344998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344999⟩, True.intro⟩, step345000⟩, step345001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162389 : Forces 13 101 11 [3,1,0,8,0,0,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step248199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248200⟩, True.intro⟩, step248201⟩, step248202⟩, True.intro⟩, step248203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96989 : Forces 13 101 10 [3,1,0,8,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step162384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162385⟩, True.intro⟩, step162386⟩, step162387⟩, True.intro⟩, step162388⟩, step162389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47217 : Forces 13 101 9 [3,1,0,8,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96984⟩, True.intro⟩, step96985⟩, step96986⟩, True.intro⟩, step96987⟩, step96988⟩, step96989⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
