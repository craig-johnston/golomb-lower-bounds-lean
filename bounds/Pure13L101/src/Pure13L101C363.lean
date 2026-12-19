import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step111032 : Forces 13 101 11 [1,5,0,8,0,0,2,9,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step111033 : Forces 13 101 11 [1,5,10,8,0,0,2,9,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step266142 : Forces 13 101 13 [1,5,0,8,10,0,2,9,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step266143 : Forces 13 101 13 [1,5,12,8,10,0,2,9,0,0,3,4] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step355891 : Forces 13 101 14 [1,5,0,8,10,12,2,9,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step355892 : Forces 13 101 14 [1,5,13,8,10,12,2,9,0,0,3,4] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step355893 : Forces 13 101 14 [1,5,0,8,10,12,2,9,13,0,3,4] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step433593 : Forces 13 101 16 [1,5,0,8,10,12,2,9,0,13,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433594 : Forces 13 101 16 [1,5,15,8,10,12,2,9,0,13,3,4] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433595 : Forces 13 101 16 [1,5,0,8,10,12,2,9,15,13,3,4] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step407336 : Forces 13 101 15 [1,5,0,8,10,12,2,9,0,13,3,4] [] Required := by
  refine splitGap ?_ step433593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355894 : Forces 13 101 14 [1,5,0,8,10,12,2,9,0,13,3,4] [] Required := by
  refine advance 5 7 ?_ step407336
  decide +kernel

theorem step266144 : Forces 13 101 13 [1,5,0,8,10,12,2,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step355891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355893⟩, step355894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355895 : Forces 13 101 14 [1,5,0,8,10,0,2,9,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step355896 : Forces 13 101 14 [1,5,13,8,10,0,2,9,12,0,3,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step355897 : Forces 13 101 14 [1,5,0,8,10,13,2,9,12,0,3,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step355898 : Forces 13 101 14 [1,5,0,8,10,0,2,9,12,13,3,4] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step266145 : Forces 13 101 13 [1,5,0,8,10,0,2,9,12,0,3,4] [] Required := by
  refine splitGap ?_ step355895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355896⟩, True.intro⟩, True.intro⟩, step355897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355899 : Forces 13 101 14 [1,5,0,8,10,0,2,9,0,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step355900 : Forces 13 101 14 [1,5,13,8,10,0,2,9,0,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step355901 : Forces 13 101 14 [1,5,0,8,10,13,2,9,0,12,3,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step355902 : Forces 13 101 14 [1,5,0,8,10,0,2,9,13,12,3,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step266146 : Forces 13 101 13 [1,5,0,8,10,0,2,9,0,12,3,4] [] Required := by
  refine splitGap ?_ step355899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355900⟩, True.intro⟩, True.intro⟩, step355901⟩, True.intro⟩, True.intro⟩, step355902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178248 : Forces 13 101 12 [1,5,0,8,10,0,2,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step266142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266143⟩, True.intro⟩, True.intro⟩, step266144⟩, True.intro⟩, True.intro⟩, step266145⟩, step266146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111034 : Forces 13 101 11 [1,5,0,8,10,0,2,9,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step178248
  decide +kernel

theorem step355903 : Forces 13 101 14 [1,5,0,8,0,10,2,9,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step355904 : Forces 13 101 14 [1,5,13,8,0,10,2,9,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step355905 : Forces 13 101 14 [1,5,0,8,13,10,2,9,0,0,3,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step407337 : Forces 13 101 15 [1,5,0,8,0,10,2,9,13,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407338 : Forces 13 101 15 [1,5,14,8,0,10,2,9,13,0,3,4] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step407339 : Forces 13 101 15 [1,5,0,8,14,10,2,9,13,0,3,4] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step407340 : Forces 13 101 15 [1,5,0,8,0,10,2,9,13,14,3,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step355906 : Forces 13 101 14 [1,5,0,8,0,10,2,9,13,0,3,4] [] Required := by
  refine splitGap ?_ step407337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407338⟩, True.intro⟩, step407339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355907 : Forces 13 101 14 [1,5,0,8,0,10,2,9,0,13,3,4] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step266147 : Forces 13 101 13 [1,5,0,8,0,10,2,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step355903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355904⟩, True.intro⟩, step355905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355906⟩, step355907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178249 : Forces 13 101 12 [1,5,0,8,0,10,2,9,0,0,3,4] [] Required := by
  refine advance 5 7 ?_ step266147
  decide +kernel

theorem step111035 : Forces 13 101 11 [1,5,0,8,0,10,2,9,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step178249
  decide +kernel

theorem step266148 : Forces 13 101 13 [1,5,0,8,0,0,2,9,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step355908 : Forces 13 101 14 [1,5,12,8,0,0,2,9,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step355909 : Forces 13 101 14 [1,5,12,8,13,0,2,9,10,0,3,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step355910 : Forces 13 101 14 [1,5,12,8,0,13,2,9,10,0,3,4] [] Required := by
  refine priced 4 [(1,p 0x1929491e2948)] ?_
  decide +kernel

theorem step355911 : Forces 13 101 14 [1,5,12,8,0,0,2,9,10,13,3,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step266149 : Forces 13 101 13 [1,5,12,8,0,0,2,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step355908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355909⟩, step355910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355912 : Forces 13 101 14 [1,5,0,8,12,0,2,9,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step355913 : Forces 13 101 14 [1,5,13,8,12,0,2,9,10,0,3,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step407341 : Forces 13 101 15 [1,5,0,8,12,13,2,9,10,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407342 : Forces 13 101 15 [1,5,14,8,12,13,2,9,10,0,3,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step407343 : Forces 13 101 15 [1,5,0,8,12,13,2,9,10,14,3,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step355914 : Forces 13 101 14 [1,5,0,8,12,13,2,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step407341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355915 : Forces 13 101 14 [1,5,0,8,12,0,2,9,10,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step266150 : Forces 13 101 13 [1,5,0,8,12,0,2,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step355912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355913⟩, True.intro⟩, True.intro⟩, step355914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355916 : Forces 13 101 14 [1,5,0,8,0,12,2,9,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355917 : Forces 13 101 14 [1,5,13,8,0,12,2,9,10,0,3,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step355918 : Forces 13 101 14 [1,5,0,8,13,12,2,9,10,0,3,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step355919 : Forces 13 101 14 [1,5,0,8,0,12,2,9,10,13,3,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step266151 : Forces 13 101 13 [1,5,0,8,0,12,2,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step355916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355917⟩, True.intro⟩, step355918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266152 : Forces 13 101 13 [1,5,0,8,0,0,2,9,10,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step178250 : Forces 13 101 12 [1,5,0,8,0,0,2,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step266148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266149⟩, True.intro⟩, step266150⟩, step266151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111036 : Forces 13 101 11 [1,5,0,8,0,0,2,9,10,0,3,4] [] Required := by
  refine advance 6 8 ?_ step178250
  decide +kernel

theorem step266153 : Forces 13 101 13 [1,5,0,8,0,0,2,9,0,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step266154 : Forces 13 101 13 [1,5,12,8,0,0,2,9,0,10,3,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step407344 : Forces 13 101 15 [1,5,0,8,12,0,2,9,0,10,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407345 : Forces 13 101 15 [1,5,14,8,12,0,2,9,0,10,3,4] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step407346 : Forces 13 101 15 [1,5,0,8,12,14,2,9,0,10,3,4] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step407347 : Forces 13 101 15 [1,5,0,8,12,0,2,9,14,10,3,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step355920 : Forces 13 101 14 [1,5,0,8,12,0,2,9,0,10,3,4] [] Required := by
  refine splitGap ?_ step407344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407345⟩, True.intro⟩, True.intro⟩, step407346⟩, True.intro⟩, True.intro⟩, step407347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266155 : Forces 13 101 13 [1,5,0,8,12,0,2,9,0,10,3,4] [] Required := by
  refine advance 9 11 ?_ step355920
  decide +kernel

theorem step266156 : Forces 13 101 13 [1,5,0,8,0,12,2,9,0,10,3,4] [] Required := by
  refine priced 10000 [(3333,p 0x94a4294a1c318818c2),(6667,p 0x94a4294a)] ?_
  decide +kernel

theorem step266157 : Forces 13 101 13 [1,5,0,8,0,0,2,9,12,10,3,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step178251 : Forces 13 101 12 [1,5,0,8,0,0,2,9,0,10,3,4] [] Required := by
  refine splitGap ?_ step266153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266154⟩, True.intro⟩, step266155⟩, step266156⟩, True.intro⟩, True.intro⟩, step266157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111037 : Forces 13 101 11 [1,5,0,8,0,0,2,9,0,10,3,4] [] Required := by
  refine advance 6 8 ?_ step178251
  decide +kernel

theorem step58666 : Forces 13 101 10 [1,5,0,8,0,0,2,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step111032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111033⟩, True.intro⟩, step111034⟩, step111035⟩, True.intro⟩, True.intro⟩, step111036⟩, step111037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111038 : Forces 13 101 11 [1,5,0,8,0,0,2,0,9,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step111039 : Forces 13 101 11 [1,5,10,8,0,0,2,0,9,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step178252 : Forces 13 101 12 [1,5,0,8,10,0,2,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266158 : Forces 13 101 13 [1,5,11,8,10,0,2,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step266159 : Forces 13 101 13 [1,5,11,8,10,12,2,0,9,0,3,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step355921 : Forces 13 101 14 [1,5,11,8,10,0,2,12,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step355922 : Forces 13 101 14 [1,5,11,8,10,13,2,12,9,0,3,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step355923 : Forces 13 101 14 [1,5,11,8,10,0,2,12,9,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step266160 : Forces 13 101 13 [1,5,11,8,10,0,2,12,9,0,3,4] [] Required := by
  refine splitGap ?_ step355921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266161 : Forces 13 101 13 [1,5,11,8,10,0,2,0,9,12,3,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step178253 : Forces 13 101 12 [1,5,11,8,10,0,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step266158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266159⟩, True.intro⟩, step266160⟩, True.intro⟩, step266161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266162 : Forces 13 101 13 [1,5,0,8,10,11,2,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step266163 : Forces 13 101 13 [1,5,12,8,10,11,2,0,9,0,3,4] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step266164 : Forces 13 101 13 [1,5,0,8,10,11,2,12,9,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step266165 : Forces 13 101 13 [1,5,0,8,10,11,2,0,9,12,3,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step178254 : Forces 13 101 12 [1,5,0,8,10,11,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step266162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266164⟩, True.intro⟩, step266165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266166 : Forces 13 101 13 [1,5,0,8,10,0,2,11,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step266167 : Forces 13 101 13 [1,5,12,8,10,0,2,11,9,0,3,4] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step266168 : Forces 13 101 13 [1,5,0,8,10,12,2,11,9,0,3,4] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step266169 : Forces 13 101 13 [1,5,0,8,10,0,2,11,9,12,3,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step178255 : Forces 13 101 12 [1,5,0,8,10,0,2,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step266166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266167⟩, True.intro⟩, True.intro⟩, step266168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178256 : Forces 13 101 12 [1,5,0,8,10,0,2,0,9,11,3,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step111040 : Forces 13 101 11 [1,5,0,8,10,0,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step178252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178253⟩, True.intro⟩, True.intro⟩, step178254⟩, True.intro⟩, step178255⟩, True.intro⟩, step178256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178257 : Forces 13 101 12 [1,5,0,8,0,10,2,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step178258 : Forces 13 101 12 [1,5,11,8,0,10,2,0,9,0,3,4] [] Required := by
  refine priced 11 [(1,p 0x3262924c941c4a0c3c72902946),(1,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step355924 : Forces 13 101 14 [1,5,0,8,11,10,2,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step355925 : Forces 13 101 14 [1,5,13,8,11,10,2,0,9,0,3,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step407348 : Forces 13 101 15 [1,5,0,8,11,10,2,13,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407349 : Forces 13 101 15 [1,5,14,8,11,10,2,13,9,0,3,4] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step407350 : Forces 13 101 15 [1,5,0,8,11,10,2,13,9,14,3,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step355926 : Forces 13 101 14 [1,5,0,8,11,10,2,13,9,0,3,4] [] Required := by
  refine splitGap ?_ step407348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355927 : Forces 13 101 14 [1,5,0,8,11,10,2,0,9,13,3,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step266170 : Forces 13 101 13 [1,5,0,8,11,10,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step355924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355926⟩, True.intro⟩, step355927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178259 : Forces 13 101 12 [1,5,0,8,11,10,2,0,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step266170
  decide +kernel

theorem step407351 : Forces 13 101 15 [1,5,0,8,0,10,2,11,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407352 : Forces 13 101 15 [1,5,14,8,0,10,2,11,9,0,3,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step407353 : Forces 13 101 15 [1,5,0,8,14,10,2,11,9,0,3,4] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step407354 : Forces 13 101 15 [1,5,0,8,0,10,2,11,9,14,3,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step355928 : Forces 13 101 14 [1,5,0,8,0,10,2,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step407351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407352⟩, True.intro⟩, step407353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266171 : Forces 13 101 13 [1,5,0,8,0,10,2,11,9,0,3,4] [] Required := by
  refine advance 6 8 ?_ step355928
  decide +kernel

theorem step178260 : Forces 13 101 12 [1,5,0,8,0,10,2,11,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step266171
  decide +kernel

theorem step355929 : Forces 13 101 14 [1,5,0,8,0,10,2,0,9,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355930 : Forces 13 101 14 [1,5,13,8,0,10,2,0,9,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355931 : Forces 13 101 14 [1,5,0,8,13,10,2,0,9,11,3,4] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step355932 : Forces 13 101 14 [1,5,0,8,0,10,2,13,9,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step266172 : Forces 13 101 13 [1,5,0,8,0,10,2,0,9,11,3,4] [] Required := by
  refine splitGap ?_ step355929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355930⟩, True.intro⟩, step355931⟩, True.intro⟩, True.intro⟩, step355932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178261 : Forces 13 101 12 [1,5,0,8,0,10,2,0,9,11,3,4] [] Required := by
  refine advance 5 7 ?_ step266172
  decide +kernel

theorem step111041 : Forces 13 101 11 [1,5,0,8,0,10,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step178257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178258⟩, True.intro⟩, step178259⟩, True.intro⟩, True.intro⟩, step178260⟩, True.intro⟩, step178261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178262 : Forces 13 101 12 [1,5,0,8,0,0,2,10,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step178263 : Forces 13 101 12 [1,5,11,8,0,0,2,10,9,0,3,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step178264 : Forces 13 101 12 [1,5,0,8,11,0,2,10,9,0,3,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step407355 : Forces 13 101 15 [1,5,0,8,0,11,2,10,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407356 : Forces 13 101 15 [1,5,14,8,0,11,2,10,9,0,3,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step433596 : Forces 13 101 16 [1,5,0,8,14,11,2,10,9,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433597 : Forces 13 101 16 [1,5,15,8,14,11,2,10,9,0,3,4] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step433598 : Forces 13 101 16 [1,5,0,8,14,11,2,10,9,15,3,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step407357 : Forces 13 101 15 [1,5,0,8,14,11,2,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step433596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407358 : Forces 13 101 15 [1,5,0,8,0,11,2,10,9,14,3,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step355933 : Forces 13 101 14 [1,5,0,8,0,11,2,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step407355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407356⟩, True.intro⟩, step407357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266173 : Forces 13 101 13 [1,5,0,8,0,11,2,10,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step355933
  decide +kernel

theorem step178265 : Forces 13 101 12 [1,5,0,8,0,11,2,10,9,0,3,4] [] Required := by
  refine advance 6 8 ?_ step266173
  decide +kernel

theorem step178266 : Forces 13 101 12 [1,5,0,8,0,0,2,10,9,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111042 : Forces 13 101 11 [1,5,0,8,0,0,2,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step178262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178263⟩, True.intro⟩, step178264⟩, step178265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178267 : Forces 13 101 12 [1,5,0,8,0,0,2,0,9,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step178268 : Forces 13 101 12 [1,5,11,8,0,0,2,0,9,10,3,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step178269 : Forces 13 101 12 [1,5,0,8,11,0,2,0,9,10,3,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step178270 : Forces 13 101 12 [1,5,0,8,0,11,2,0,9,10,3,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step178271 : Forces 13 101 12 [1,5,0,8,0,0,2,11,9,10,3,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step111043 : Forces 13 101 11 [1,5,0,8,0,0,2,0,9,10,3,4] [] Required := by
  refine splitGap ?_ step178267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178268⟩, True.intro⟩, step178269⟩, step178270⟩, True.intro⟩, step178271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58667 : Forces 13 101 10 [1,5,0,8,0,0,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step111038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111039⟩, True.intro⟩, step111040⟩, step111041⟩, True.intro⟩, step111042⟩, True.intro⟩, step111043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111044 : Forces 13 101 11 [1,5,0,8,0,0,2,0,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step111045 : Forces 13 101 11 [1,5,10,8,0,0,2,0,0,9,3,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step178272 : Forces 13 101 12 [1,5,0,8,10,0,2,0,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178273 : Forces 13 101 12 [1,5,11,8,10,0,2,0,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step407359 : Forces 13 101 15 [1,5,0,8,10,11,2,0,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step407360 : Forces 13 101 15 [1,5,14,8,10,11,2,0,0,9,3,4] [] Required := by
  refine priced 2 [(1,p 0xaa2420e)] ?_
  decide +kernel

theorem step407361 : Forces 13 101 15 [1,5,0,8,10,11,2,14,0,9,3,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step407362 : Forces 13 101 15 [1,5,0,8,10,11,2,0,14,9,3,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step355934 : Forces 13 101 14 [1,5,0,8,10,11,2,0,0,9,3,4] [] Required := by
  refine splitGap ?_ step407359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407361⟩, step407362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266174 : Forces 13 101 13 [1,5,0,8,10,11,2,0,0,9,3,4] [] Required := by
  refine advance 5 7 ?_ step355934
  decide +kernel

theorem step178274 : Forces 13 101 12 [1,5,0,8,10,11,2,0,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step266174
  decide +kernel

theorem step407363 : Forces 13 101 15 [1,5,0,8,10,0,2,11,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step433599 : Forces 13 101 16 [1,5,14,8,10,0,2,11,0,9,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step433600 : Forces 13 101 16 [1,5,14,8,10,15,2,11,0,9,3,4] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step433601 : Forces 13 101 16 [1,5,14,8,10,0,2,11,15,9,3,4] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step407364 : Forces 13 101 15 [1,5,14,8,10,0,2,11,0,9,3,4] [] Required := by
  refine splitGap ?_ step433599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433600⟩, True.intro⟩, True.intro⟩, step433601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407365 : Forces 13 101 15 [1,5,0,8,10,14,2,11,0,9,3,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step407366 : Forces 13 101 15 [1,5,0,8,10,0,2,11,14,9,3,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step355935 : Forces 13 101 14 [1,5,0,8,10,0,2,11,0,9,3,4] [] Required := by
  refine splitGap ?_ step407363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407364⟩, True.intro⟩, True.intro⟩, step407365⟩, True.intro⟩, True.intro⟩, step407366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266175 : Forces 13 101 13 [1,5,0,8,10,0,2,11,0,9,3,4] [] Required := by
  refine advance 6 8 ?_ step355935
  decide +kernel

theorem step178275 : Forces 13 101 12 [1,5,0,8,10,0,2,11,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step266175
  decide +kernel

theorem step355936 : Forces 13 101 14 [1,5,0,8,10,0,2,0,11,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step355937 : Forces 13 101 14 [1,5,13,8,10,0,2,0,11,9,3,4] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step355938 : Forces 13 101 14 [1,5,0,8,10,13,2,0,11,9,3,4] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step355939 : Forces 13 101 14 [1,5,0,8,10,0,2,13,11,9,3,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step266176 : Forces 13 101 13 [1,5,0,8,10,0,2,0,11,9,3,4] [] Required := by
  refine splitGap ?_ step355936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355937⟩, True.intro⟩, True.intro⟩, step355938⟩, True.intro⟩, step355939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178276 : Forces 13 101 12 [1,5,0,8,10,0,2,0,11,9,3,4] [] Required := by
  refine advance 9 11 ?_ step266176
  decide +kernel

theorem step111046 : Forces 13 101 11 [1,5,0,8,10,0,2,0,0,9,3,4] [] Required := by
  refine splitGap ?_ step178272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178273⟩, True.intro⟩, True.intro⟩, step178274⟩, True.intro⟩, step178275⟩, step178276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111047 : Forces 13 101 11 [1,5,0,8,0,10,2,0,0,9,3,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step111048 : Forces 13 101 11 [1,5,0,8,0,0,2,10,0,9,3,4] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step178277 : Forces 13 101 12 [1,5,0,8,0,0,2,0,10,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step178278 : Forces 13 101 12 [1,5,11,8,0,0,2,0,10,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step178279 : Forces 13 101 12 [1,5,0,8,11,0,2,0,10,9,3,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step407367 : Forces 13 101 15 [1,5,0,8,0,11,2,0,10,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step407368 : Forces 13 101 15 [1,5,14,8,0,11,2,0,10,9,3,4] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step407369 : Forces 13 101 15 [1,5,0,8,14,11,2,0,10,9,3,4] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step407370 : Forces 13 101 15 [1,5,0,8,0,11,2,14,10,9,3,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step355940 : Forces 13 101 14 [1,5,0,8,0,11,2,0,10,9,3,4] [] Required := by
  refine splitGap ?_ step407367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407368⟩, True.intro⟩, step407369⟩, True.intro⟩, True.intro⟩, step407370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266177 : Forces 13 101 13 [1,5,0,8,0,11,2,0,10,9,3,4] [] Required := by
  refine advance 5 7 ?_ step355940
  decide +kernel

theorem step178280 : Forces 13 101 12 [1,5,0,8,0,11,2,0,10,9,3,4] [] Required := by
  refine advance 9 11 ?_ step266177
  decide +kernel

theorem step178281 : Forces 13 101 12 [1,5,0,8,0,0,2,11,10,9,3,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111049 : Forces 13 101 11 [1,5,0,8,0,0,2,0,10,9,3,4] [] Required := by
  refine splitGap ?_ step178277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178278⟩, True.intro⟩, step178279⟩, step178280⟩, True.intro⟩, step178281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58668 : Forces 13 101 10 [1,5,0,8,0,0,2,0,0,9,3,4] [] Required := by
  refine splitGap ?_ step111044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111045⟩, True.intro⟩, step111046⟩, step111047⟩, True.intro⟩, step111048⟩, step111049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58669 : Forces 13 101 10 [1,5,0,0,8,0,2,0,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111050 : Forces 13 101 11 [1,5,9,0,8,0,2,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step111051 : Forces 13 101 11 [1,5,9,10,8,0,2,0,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step111052 : Forces 13 101 11 [1,5,9,0,8,10,2,0,0,0,3,4] [] Required := by
  refine priced 8 [(2,p 0x194d12107162106),(1,p 0x5d344841c2108),(1,p 0x1344841c2108)] ?_
  decide +kernel

theorem step178282 : Forces 13 101 12 [1,5,9,0,8,0,2,10,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step178283 : Forces 13 101 12 [1,5,9,11,8,0,2,10,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step178284 : Forces 13 101 12 [1,5,9,0,8,11,2,10,0,0,3,4] [] Required := by
  refine priced 2 [(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step355941 : Forces 13 101 14 [1,5,9,0,8,0,2,10,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step355942 : Forces 13 101 14 [1,5,9,13,8,0,2,10,11,0,3,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step355943 : Forces 13 101 14 [1,5,9,0,8,13,2,10,11,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step355944 : Forces 13 101 14 [1,5,9,0,8,0,2,10,11,13,3,4] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step266178 : Forces 13 101 13 [1,5,9,0,8,0,2,10,11,0,3,4] [] Required := by
  refine splitGap ?_ step355941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355942⟩, True.intro⟩, step355943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178285 : Forces 13 101 12 [1,5,9,0,8,0,2,10,11,0,3,4] [] Required := by
  refine advance 6 8 ?_ step266178
  decide +kernel

theorem step178286 : Forces 13 101 12 [1,5,9,0,8,0,2,10,0,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step111053 : Forces 13 101 11 [1,5,9,0,8,0,2,10,0,0,3,4] [] Required := by
  refine splitGap ?_ step178282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178283⟩, True.intro⟩, step178284⟩, True.intro⟩, True.intro⟩, step178285⟩, step178286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178287 : Forces 13 101 12 [1,5,9,0,8,0,2,0,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178288 : Forces 13 101 12 [1,5,9,11,8,0,2,0,10,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step266179 : Forces 13 101 13 [1,5,9,0,8,11,2,0,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step266180 : Forces 13 101 13 [1,5,9,12,8,11,2,0,10,0,3,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step266181 : Forces 13 101 13 [1,5,9,0,8,11,2,12,10,0,3,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step266182 : Forces 13 101 13 [1,5,9,0,8,11,2,0,10,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step178289 : Forces 13 101 12 [1,5,9,0,8,11,2,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step266179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266181⟩, True.intro⟩, step266182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266183 : Forces 13 101 13 [1,5,9,0,8,0,2,11,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step266184 : Forces 13 101 13 [1,5,9,12,8,0,2,11,10,0,3,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step266185 : Forces 13 101 13 [1,5,9,0,8,12,2,11,10,0,3,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step266186 : Forces 13 101 13 [1,5,9,0,8,0,2,11,10,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step178290 : Forces 13 101 12 [1,5,9,0,8,0,2,11,10,0,3,4] [] Required := by
  refine splitGap ?_ step266183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266184⟩, True.intro⟩, step266185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178291 : Forces 13 101 12 [1,5,9,0,8,0,2,0,10,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step111054 : Forces 13 101 11 [1,5,9,0,8,0,2,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step178287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178288⟩, True.intro⟩, step178289⟩, True.intro⟩, step178290⟩, True.intro⟩, step178291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111055 : Forces 13 101 11 [1,5,9,0,8,0,2,0,0,10,3,4] [] Required := by
  refine priced 9999 [(769,p 0xca6420e3c731458a41842082102),(769,p 0x2a890838f18c5162106),(1539,p 0x2a89083873182108),(1538,p 0x2689083863182108)] ?_
  decide +kernel

theorem step58670 : Forces 13 101 10 [1,5,9,0,8,0,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step111050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111051⟩, True.intro⟩, step111052⟩, True.intro⟩, step111053⟩, step111054⟩, step111055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111056 : Forces 13 101 11 [1,5,0,9,8,0,2,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step111057 : Forces 13 101 11 [1,5,10,9,8,0,2,0,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step178292 : Forces 13 101 12 [1,5,0,9,8,10,2,0,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step178293 : Forces 13 101 12 [1,5,11,9,8,10,2,0,0,0,3,4] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step407371 : Forces 13 101 15 [1,5,0,9,8,10,2,11,0,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step407372 : Forces 13 101 15 [1,5,14,9,8,10,2,11,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step407373 : Forces 13 101 15 [1,5,0,9,8,10,2,11,14,0,3,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step407374 : Forces 13 101 15 [1,5,0,9,8,10,2,11,0,14,3,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step355945 : Forces 13 101 14 [1,5,0,9,8,10,2,11,0,0,3,4] [] Required := by
  refine splitGap ?_ step407371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407373⟩, step407374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266187 : Forces 13 101 13 [1,5,0,9,8,10,2,11,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step355945
  decide +kernel

theorem step178294 : Forces 13 101 12 [1,5,0,9,8,10,2,11,0,0,3,4] [] Required := by
  refine advance 5 7 ?_ step266187
  decide +kernel

theorem step355946 : Forces 13 101 14 [1,5,0,9,8,10,2,0,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step355947 : Forces 13 101 14 [1,5,13,9,8,10,2,0,11,0,3,4] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step355948 : Forces 13 101 14 [1,5,0,9,8,10,2,13,11,0,3,4] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step355949 : Forces 13 101 14 [1,5,0,9,8,10,2,0,11,13,3,4] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step266188 : Forces 13 101 13 [1,5,0,9,8,10,2,0,11,0,3,4] [] Required := by
  refine splitGap ?_ step355946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355948⟩, True.intro⟩, step355949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178295 : Forces 13 101 12 [1,5,0,9,8,10,2,0,11,0,3,4] [] Required := by
  refine advance 5 7 ?_ step266188
  decide +kernel

theorem step178296 : Forces 13 101 12 [1,5,0,9,8,10,2,0,0,11,3,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step111058 : Forces 13 101 11 [1,5,0,9,8,10,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step178292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178294⟩, step178295⟩, step178296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178297 : Forces 13 101 12 [1,5,0,9,8,0,2,10,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step178298 : Forces 13 101 12 [1,5,11,9,8,0,2,10,0,0,3,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step407375 : Forces 13 101 15 [1,5,0,9,8,11,2,10,0,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step407376 : Forces 13 101 15 [1,5,14,9,8,11,2,10,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step433602 : Forces 13 101 16 [1,5,0,9,8,11,2,10,14,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433603 : Forces 13 101 16 [1,5,15,9,8,11,2,10,14,0,3,4] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step444983 : Forces 13 101 17 [1,5,0,9,8,11,2,10,14,15,3,4] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step444984 : Forces 13 101 17 [1,5,16,9,8,11,2,10,14,15,3,4] [] Required := by
  refine collision 0 3 9 12 22 ?_
  decide +kernel

theorem step433604 : Forces 13 101 16 [1,5,0,9,8,11,2,10,14,15,3,4] [] Required := by
  refine splitGap ?_ step444983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407377 : Forces 13 101 15 [1,5,0,9,8,11,2,10,14,0,3,4] [] Required := by
  refine splitGap ?_ step433602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407378 : Forces 13 101 15 [1,5,0,9,8,11,2,10,0,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step355950 : Forces 13 101 14 [1,5,0,9,8,11,2,10,0,0,3,4] [] Required := by
  refine splitGap ?_ step407375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407377⟩, step407378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266189 : Forces 13 101 13 [1,5,0,9,8,11,2,10,0,0,3,4] [] Required := by
  refine advance 5 7 ?_ step355950
  decide +kernel

theorem step178299 : Forces 13 101 12 [1,5,0,9,8,11,2,10,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step266189
  decide +kernel

theorem step355951 : Forces 13 101 14 [1,5,0,9,8,0,2,10,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step407379 : Forces 13 101 15 [1,5,13,9,8,0,2,10,11,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step407380 : Forces 13 101 15 [1,5,13,9,8,14,2,10,11,0,3,4] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step407381 : Forces 13 101 15 [1,5,13,9,8,0,2,10,11,14,3,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step355952 : Forces 13 101 14 [1,5,13,9,8,0,2,10,11,0,3,4] [] Required := by
  refine splitGap ?_ step407379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355953 : Forces 13 101 14 [1,5,0,9,8,13,2,10,11,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step355954 : Forces 13 101 14 [1,5,0,9,8,0,2,10,11,13,3,4] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step266190 : Forces 13 101 13 [1,5,0,9,8,0,2,10,11,0,3,4] [] Required := by
  refine splitGap ?_ step355951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355952⟩, True.intro⟩, True.intro⟩, step355953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178300 : Forces 13 101 12 [1,5,0,9,8,0,2,10,11,0,3,4] [] Required := by
  refine advance 6 8 ?_ step266190
  decide +kernel

theorem step355955 : Forces 13 101 14 [1,5,0,9,8,0,2,10,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step355956 : Forces 13 101 14 [1,5,13,9,8,0,2,10,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355957 : Forces 13 101 14 [1,5,0,9,8,13,2,10,0,11,3,4] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step355958 : Forces 13 101 14 [1,5,0,9,8,0,2,10,13,11,3,4] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step266191 : Forces 13 101 13 [1,5,0,9,8,0,2,10,0,11,3,4] [] Required := by
  refine splitGap ?_ step355955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355956⟩, True.intro⟩, True.intro⟩, step355957⟩, True.intro⟩, True.intro⟩, step355958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178301 : Forces 13 101 12 [1,5,0,9,8,0,2,10,0,11,3,4] [] Required := by
  refine advance 6 8 ?_ step266191
  decide +kernel

theorem step111059 : Forces 13 101 11 [1,5,0,9,8,0,2,10,0,0,3,4] [] Required := by
  refine splitGap ?_ step178297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178298⟩, True.intro⟩, True.intro⟩, step178299⟩, True.intro⟩, True.intro⟩, step178300⟩, step178301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178302 : Forces 13 101 12 [1,5,0,9,8,0,2,0,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178303 : Forces 13 101 12 [1,5,11,9,8,0,2,0,10,0,3,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step266192 : Forces 13 101 13 [1,5,0,9,8,11,2,0,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step266193 : Forces 13 101 13 [1,5,12,9,8,11,2,0,10,0,3,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step266194 : Forces 13 101 13 [1,5,0,9,8,11,2,12,10,0,3,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step266195 : Forces 13 101 13 [1,5,0,9,8,11,2,0,10,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step178304 : Forces 13 101 12 [1,5,0,9,8,11,2,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step266192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266194⟩, True.intro⟩, step266195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266196 : Forces 13 101 13 [1,5,0,9,8,0,2,11,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step266197 : Forces 13 101 13 [1,5,12,9,8,0,2,11,10,0,3,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step266198 : Forces 13 101 13 [1,5,0,9,8,12,2,11,10,0,3,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step266199 : Forces 13 101 13 [1,5,0,9,8,0,2,11,10,12,3,4] [] Required := by
  refine priced 10000 [(430,p 0x4c831441882c518828c2),(645,p 0x44831439882c518828c2),(108,p 0x22398a1c318818c2)] ?_
  decide +kernel

theorem step178305 : Forces 13 101 12 [1,5,0,9,8,0,2,11,10,0,3,4] [] Required := by
  refine splitGap ?_ step266196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266197⟩, True.intro⟩, True.intro⟩, step266198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266200 : Forces 13 101 13 [1,5,0,9,8,0,2,0,10,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266201 : Forces 13 101 13 [1,5,12,9,8,0,2,0,10,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step266202 : Forces 13 101 13 [1,5,0,9,8,12,2,0,10,11,3,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step266203 : Forces 13 101 13 [1,5,0,9,8,0,2,12,10,11,3,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step178306 : Forces 13 101 12 [1,5,0,9,8,0,2,0,10,11,3,4] [] Required := by
  refine splitGap ?_ step266200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266201⟩, True.intro⟩, True.intro⟩, step266202⟩, True.intro⟩, step266203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111060 : Forces 13 101 11 [1,5,0,9,8,0,2,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step178302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178303⟩, True.intro⟩, True.intro⟩, step178304⟩, True.intro⟩, step178305⟩, True.intro⟩, step178306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111061 : Forces 13 101 11 [1,5,0,9,8,0,2,0,0,10,3,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step58671 : Forces 13 101 10 [1,5,0,9,8,0,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step111056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111057⟩, True.intro⟩, True.intro⟩, step111058⟩, True.intro⟩, step111059⟩, step111060⟩, step111061⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
