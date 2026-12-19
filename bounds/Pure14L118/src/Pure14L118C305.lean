import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step15922 : Forces 14 118 10 [1,3,0,0,0,9,7,5,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step29588 : Forces 14 118 11 [1,3,0,0,0,0,7,5,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step29589 : Forces 14 118 11 [1,3,10,0,0,0,7,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step54640 : Forces 14 118 12 [1,3,0,10,0,0,7,5,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step54641 : Forces 14 118 12 [1,3,11,10,0,0,7,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step54642 : Forces 14 118 12 [1,3,0,10,11,0,7,5,9,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step54643 : Forces 14 118 12 [1,3,0,10,0,11,7,5,9,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x36d9aa48d5205a8e29462641482c518828c2),(186,p 0xdae5292294822314824418820c2),(555,p 0xdae529229481e294824418820c2),(741,p 0x6d529491a29481c318818c2)] ?_
  decide +kernel

theorem step54644 : Forces 14 118 12 [1,3,0,10,0,0,7,5,9,11,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step54645 : Forces 14 118 12 [1,3,0,10,0,0,7,5,9,0,11,6,2] [] Required := by
  refine priced 5003 [(278,p 0x1b35491aa40b51caa641482c518828c2),(833,p 0xa52879629481c318818c2)] ?_
  decide +kernel

theorem step29590 : Forces 14 118 11 [1,3,0,10,0,0,7,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step54640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54641⟩, True.intro⟩, step54642⟩, step54643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54644⟩, step54645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54646 : Forces 14 118 12 [1,3,0,0,10,0,7,5,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step54647 : Forces 14 118 12 [1,3,11,0,10,0,7,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step54648 : Forces 14 118 12 [1,3,0,11,10,0,7,5,9,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step54649 : Forces 14 118 12 [1,3,0,0,10,11,7,5,9,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step54650 : Forces 14 118 12 [1,3,0,0,10,0,7,5,9,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a18b48b5a0992628d2c518828c2)] ?_
  decide +kernel

theorem step54651 : Forces 14 118 12 [1,3,0,0,10,0,7,5,9,0,11,6,2] [] Required := by
  refine priced 10004 [(667,p 0x1b354918a40b51c99262912c518828c2),(1333,p 0x294a0e630b1c318818c2)] ?_
  decide +kernel

theorem step29591 : Forces 14 118 11 [1,3,0,0,10,0,7,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step54646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54647⟩, step54648⟩, True.intro⟩, step54649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54650⟩, step54651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29592 : Forces 14 118 11 [1,3,0,0,0,10,7,5,9,0,0,6,2] [] Required := by
  refine priced 10002 [(952,p 0x36d96a48a520528e44f24418820c2),(477,p 0xdae52923cb24418820c2),(476,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step29593 : Forces 14 118 11 [1,3,0,0,0,0,7,5,9,10,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step29594 : Forces 14 118 11 [1,3,0,0,0,0,7,5,9,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a59218c6)] ?_
  decide +kernel

theorem step15923 : Forces 14 118 10 [1,3,0,0,0,0,7,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step29588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29589⟩, step29590⟩, step29591⟩, step29592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29593⟩, step29594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29595 : Forces 14 118 11 [1,3,0,0,0,0,7,5,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step29596 : Forces 14 118 11 [1,3,10,0,0,0,7,5,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a46962108)] ?_
  decide +kernel

theorem step54652 : Forces 14 118 12 [1,3,0,10,0,0,7,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step54653 : Forces 14 118 12 [1,3,11,10,0,0,7,5,0,9,0,6,2] [] Required := by
  refine priced 10001 [(108,p 0x366ad45ca4a0524e4d11ca40a51852882942),(215,p 0x366ad45ca4a0524e44f18a40a51852882942),(107,p 0x366ad454a4a0524e44f18a40a51852882942),(430,p 0xd9ab51529281293913c62902946),(215,p 0xd9ab51529281293913c52902946),(108,p 0x6cd5a8a94940949c89e2948),(322,p 0x6cb5a8a94940949c89e2948),(323,p 0x6cb5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step137030 : Forces 14 118 14 [1,3,0,10,11,0,7,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step137031 : Forces 14 118 14 [1,3,13,10,11,0,7,5,0,9,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad45ca4a0524e4483143188),(527,p 0x366ad454a4a0524e4483143188),(526,p 0x1b356a2a5250292722398a)] ?_
  decide +kernel

theorem step163179 : Forces 14 118 15 [1,3,0,10,11,13,7,5,0,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step163180 : Forces 14 118 15 [1,3,14,10,11,13,7,5,0,9,0,6,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step163181 : Forces 14 118 15 [1,3,0,10,11,13,7,5,14,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step163182 : Forces 14 118 15 [1,3,0,10,11,13,7,5,0,9,14,6,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step137032 : Forces 14 118 14 [1,3,0,10,11,13,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step163179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163181⟩, True.intro⟩, step163182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137033 : Forces 14 118 14 [1,3,0,10,11,0,7,5,13,9,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step137034 : Forces 14 118 14 [1,3,0,10,11,0,7,5,0,9,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step94637 : Forces 14 118 13 [1,3,0,10,11,0,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step137030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137031⟩, True.intro⟩, True.intro⟩, step137032⟩, True.intro⟩, True.intro⟩, step137033⟩, True.intro⟩, step137034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54654 : Forces 14 118 12 [1,3,0,10,11,0,7,5,0,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step94637
  decide +kernel

theorem step54655 : Forces 14 118 12 [1,3,0,10,0,11,7,5,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a5250292722314824418820c2)] ?_
  decide +kernel

theorem step54656 : Forces 14 118 12 [1,3,0,10,0,0,7,5,11,9,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step54657 : Forces 14 118 12 [1,3,0,10,0,0,7,5,0,9,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0xb94940a49c8a2314824418820c2),(834,p 0xa94940949c89e294824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step29597 : Forces 14 118 11 [1,3,0,10,0,0,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step54652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54653⟩, True.intro⟩, step54654⟩, step54655⟩, True.intro⟩, True.intro⟩, step54656⟩, True.intro⟩, step54657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54658 : Forces 14 118 12 [1,3,0,0,10,0,7,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step54659 : Forces 14 118 12 [1,3,11,0,10,0,7,5,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step137035 : Forces 14 118 14 [1,3,0,11,10,0,7,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step137036 : Forces 14 118 14 [1,3,13,11,10,0,7,5,0,9,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad45ca4a0524e4483143188),(527,p 0x366ad454a4a0524e4483143188),(526,p 0x1b356a2a5250292722398a)] ?_
  decide +kernel

theorem step163183 : Forces 14 118 15 [1,3,0,11,10,13,7,5,0,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step163184 : Forces 14 118 15 [1,3,14,11,10,13,7,5,0,9,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step163185 : Forces 14 118 15 [1,3,0,11,10,13,7,5,14,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step163186 : Forces 14 118 15 [1,3,0,11,10,13,7,5,0,9,14,6,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step137037 : Forces 14 118 14 [1,3,0,11,10,13,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step163183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163185⟩, True.intro⟩, step163186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137038 : Forces 14 118 14 [1,3,0,11,10,0,7,5,13,9,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step137039 : Forces 14 118 14 [1,3,0,11,10,0,7,5,0,9,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step94638 : Forces 14 118 13 [1,3,0,11,10,0,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step137035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137036⟩, True.intro⟩, True.intro⟩, step137037⟩, True.intro⟩, True.intro⟩, step137038⟩, True.intro⟩, step137039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54660 : Forces 14 118 12 [1,3,0,11,10,0,7,5,0,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step94638
  decide +kernel

theorem step54661 : Forces 14 118 12 [1,3,0,0,10,11,7,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a5250292712930d24418820c2),(834,p 0xd9ab515292812938d24418820c2)] ?_
  decide +kernel

theorem step54662 : Forces 14 118 12 [1,3,0,0,10,0,7,5,11,9,0,6,2] [] Required := by
  refine priced 10000 [(385,p 0x1b356a1ab48b5a0a92628f2c518828c2),(128,p 0x1b356a1ab48b5a0990628f2c518828c2),(256,p 0xd9ab50b5a4990628d2c518828c2),(513,p 0x6cd5a888e628b24418820c2)] ?_
  decide +kernel

theorem step137040 : Forces 14 118 14 [1,3,0,0,10,0,7,5,0,9,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step137041 : Forces 14 118 14 [1,3,13,0,10,0,7,5,0,9,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step163187 : Forces 14 118 15 [1,3,0,13,10,0,7,5,0,9,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step163188 : Forces 14 118 15 [1,3,14,13,10,0,7,5,0,9,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163189 : Forces 14 118 15 [1,3,0,13,10,14,7,5,0,9,11,6,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step163190 : Forces 14 118 15 [1,3,0,13,10,0,7,5,14,9,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step137042 : Forces 14 118 14 [1,3,0,13,10,0,7,5,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step163187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163188⟩, True.intro⟩, True.intro⟩, step163189⟩, True.intro⟩, True.intro⟩, step163190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137043 : Forces 14 118 14 [1,3,0,0,10,13,7,5,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step137044 : Forces 14 118 14 [1,3,0,0,10,0,7,5,13,9,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step94639 : Forces 14 118 13 [1,3,0,0,10,0,7,5,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step137040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137041⟩, step137042⟩, True.intro⟩, step137043⟩, True.intro⟩, True.intro⟩, step137044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54663 : Forces 14 118 12 [1,3,0,0,10,0,7,5,0,9,11,6,2] [] Required := by
  refine advance 6 8 ?_ step94639
  decide +kernel

theorem step29598 : Forces 14 118 11 [1,3,0,0,10,0,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step54658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54659⟩, step54660⟩, True.intro⟩, step54661⟩, True.intro⟩, True.intro⟩, step54662⟩, True.intro⟩, step54663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29599 : Forces 14 118 11 [1,3,0,0,0,10,7,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step29600 : Forces 14 118 11 [1,3,0,0,0,0,7,5,10,9,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step29601 : Forces 14 118 11 [1,3,0,0,0,0,7,5,0,9,10,6,2] [] Required := by
  refine priced 9999 [(227,p 0x1b35281693934512c518828c2),(1250,p 0x1529281293913cb24418820c2),(114,p 0x1529281293913cb24318818c2),(909,p 0x6962108)] ?_
  decide +kernel

theorem step15924 : Forces 14 118 10 [1,3,0,0,0,0,7,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step29595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29596⟩, step29597⟩, step29598⟩, step29599⟩, True.intro⟩, True.intro⟩, step29600⟩, True.intro⟩, step29601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29602 : Forces 14 118 11 [1,3,0,0,0,0,7,5,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d2814939344f34518828c2),(2,p 0x6d529281293913cd24418820c2),(2,p 0x2a992940f3491c318818c2)] ?_
  decide +kernel

theorem step29603 : Forces 14 118 11 [1,3,10,0,0,0,7,5,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step54664 : Forces 14 118 12 [1,3,0,10,0,0,7,5,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step54665 : Forces 14 118 12 [1,3,11,10,0,0,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step137045 : Forces 14 118 14 [1,3,0,10,11,0,7,5,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step137046 : Forces 14 118 14 [1,3,13,10,11,0,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163191 : Forces 14 118 15 [1,3,0,10,11,13,7,5,0,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step163192 : Forces 14 118 15 [1,3,14,10,11,13,7,5,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181358 : Forces 14 118 17 [1,3,0,10,11,13,7,5,14,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181359 : Forces 14 118 17 [1,3,16,10,11,13,7,5,14,0,9,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181360 : Forces 14 118 17 [1,3,0,10,11,13,7,5,14,16,9,6,2] [] Required := by
  refine collision 4 7 9 12 31 ?_
  decide +kernel

theorem step174724 : Forces 14 118 16 [1,3,0,10,11,13,7,5,14,0,9,6,2] [] Required := by
  refine splitGap ?_ step181358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163193 : Forces 14 118 15 [1,3,0,10,11,13,7,5,14,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step174724
  decide +kernel

theorem step163194 : Forces 14 118 15 [1,3,0,10,11,13,7,5,0,14,9,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step137047 : Forces 14 118 14 [1,3,0,10,11,13,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step163191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163193⟩, step163194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163195 : Forces 14 118 15 [1,3,0,10,11,0,7,5,13,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163196 : Forces 14 118 15 [1,3,14,10,11,0,7,5,13,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163197 : Forces 14 118 15 [1,3,0,10,11,14,7,5,13,0,9,6,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step163198 : Forces 14 118 15 [1,3,0,10,11,0,7,5,13,14,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step137048 : Forces 14 118 14 [1,3,0,10,11,0,7,5,13,0,9,6,2] [] Required := by
  refine splitGap ?_ step163195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163196⟩, True.intro⟩, True.intro⟩, step163197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163199 : Forces 14 118 15 [1,3,0,10,11,0,7,5,0,13,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step163200 : Forces 14 118 15 [1,3,14,10,11,0,7,5,0,13,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163201 : Forces 14 118 15 [1,3,0,10,11,14,7,5,0,13,9,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step163202 : Forces 14 118 15 [1,3,0,10,11,0,7,5,14,13,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step137049 : Forces 14 118 14 [1,3,0,10,11,0,7,5,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step163199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163200⟩, True.intro⟩, True.intro⟩, step163201⟩, True.intro⟩, True.intro⟩, step163202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94640 : Forces 14 118 13 [1,3,0,10,11,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step137045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137046⟩, True.intro⟩, True.intro⟩, step137047⟩, True.intro⟩, True.intro⟩, step137048⟩, step137049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54666 : Forces 14 118 12 [1,3,0,10,11,0,7,5,0,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step94640
  decide +kernel

theorem step137050 : Forces 14 118 14 [1,3,0,10,0,11,7,5,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step137051 : Forces 14 118 14 [1,3,13,10,0,11,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137052 : Forces 14 118 14 [1,3,0,10,13,11,7,5,0,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step137053 : Forces 14 118 14 [1,3,0,10,0,11,7,5,13,0,9,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step163203 : Forces 14 118 15 [1,3,0,10,0,11,7,5,0,13,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step163204 : Forces 14 118 15 [1,3,14,10,0,11,7,5,0,13,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181361 : Forces 14 118 17 [1,3,0,10,14,11,7,5,0,13,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step181362 : Forces 14 118 17 [1,3,16,10,14,11,7,5,0,13,9,6,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step181363 : Forces 14 118 17 [1,3,0,10,14,11,7,5,16,13,9,6,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step174725 : Forces 14 118 16 [1,3,0,10,14,11,7,5,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step181361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163205 : Forces 14 118 15 [1,3,0,10,14,11,7,5,0,13,9,6,2] [] Required := by
  refine advance 10 12 ?_ step174725
  decide +kernel

theorem step163206 : Forces 14 118 15 [1,3,0,10,0,11,7,5,14,13,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step137054 : Forces 14 118 14 [1,3,0,10,0,11,7,5,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step163203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163204⟩, True.intro⟩, step163205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94641 : Forces 14 118 13 [1,3,0,10,0,11,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step137050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137051⟩, True.intro⟩, step137052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137053⟩, step137054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54667 : Forces 14 118 12 [1,3,0,10,0,11,7,5,0,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step94641
  decide +kernel

theorem step54668 : Forces 14 118 12 [1,3,0,10,0,0,7,5,11,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step54669 : Forces 14 118 12 [1,3,0,10,0,0,7,5,0,11,9,6,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a241482c518828c2),(641,p 0xa94940949c89e294824418820c2),(513,p 0x1a294a),(513,p 0x294a)] ?_
  decide +kernel

theorem step29604 : Forces 14 118 11 [1,3,0,10,0,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step54664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54665⟩, True.intro⟩, step54666⟩, step54667⟩, True.intro⟩, True.intro⟩, step54668⟩, step54669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54670 : Forces 14 118 12 [1,3,0,0,10,0,7,5,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step54671 : Forces 14 118 12 [1,3,11,0,10,0,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step137055 : Forces 14 118 14 [1,3,0,11,10,0,7,5,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step137056 : Forces 14 118 14 [1,3,13,11,10,0,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163207 : Forces 14 118 15 [1,3,0,11,10,13,7,5,0,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step163208 : Forces 14 118 15 [1,3,14,11,10,13,7,5,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181364 : Forces 14 118 17 [1,3,0,11,10,13,7,5,14,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181365 : Forces 14 118 17 [1,3,16,11,10,13,7,5,14,0,9,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181366 : Forces 14 118 17 [1,3,0,11,10,13,7,5,14,16,9,6,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step174726 : Forces 14 118 16 [1,3,0,11,10,13,7,5,14,0,9,6,2] [] Required := by
  refine splitGap ?_ step181364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163209 : Forces 14 118 15 [1,3,0,11,10,13,7,5,14,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step174726
  decide +kernel

theorem step163210 : Forces 14 118 15 [1,3,0,11,10,13,7,5,0,14,9,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step137057 : Forces 14 118 14 [1,3,0,11,10,13,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step163207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163209⟩, step163210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163211 : Forces 14 118 15 [1,3,0,11,10,0,7,5,13,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163212 : Forces 14 118 15 [1,3,14,11,10,0,7,5,13,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163213 : Forces 14 118 15 [1,3,0,11,10,14,7,5,13,0,9,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step163214 : Forces 14 118 15 [1,3,0,11,10,0,7,5,13,14,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step137058 : Forces 14 118 14 [1,3,0,11,10,0,7,5,13,0,9,6,2] [] Required := by
  refine splitGap ?_ step163211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163212⟩, True.intro⟩, True.intro⟩, step163213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163215 : Forces 14 118 15 [1,3,0,11,10,0,7,5,0,13,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step163216 : Forces 14 118 15 [1,3,14,11,10,0,7,5,0,13,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163217 : Forces 14 118 15 [1,3,0,11,10,14,7,5,0,13,9,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step163218 : Forces 14 118 15 [1,3,0,11,10,0,7,5,14,13,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step137059 : Forces 14 118 14 [1,3,0,11,10,0,7,5,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step163215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163216⟩, True.intro⟩, True.intro⟩, step163217⟩, True.intro⟩, True.intro⟩, step163218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94642 : Forces 14 118 13 [1,3,0,11,10,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step137055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137056⟩, True.intro⟩, True.intro⟩, step137057⟩, True.intro⟩, True.intro⟩, step137058⟩, step137059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54672 : Forces 14 118 12 [1,3,0,11,10,0,7,5,0,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step94642
  decide +kernel

theorem step54673 : Forces 14 118 12 [1,3,0,0,10,11,7,5,0,0,9,6,2] [] Required := by
  refine priced 10000 [(833,p 0x6d5292812938d24418820c2),(834,p 0x655252812938b1c318818c2),(833,p 0x5d3252812938b1c318818c2),(1667,p 0x2108)] ?_
  decide +kernel

theorem step54674 : Forces 14 118 12 [1,3,0,0,10,0,7,5,11,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step137060 : Forces 14 118 14 [1,3,0,0,10,0,7,5,0,11,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step137061 : Forces 14 118 14 [1,3,13,0,10,0,7,5,0,11,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163219 : Forces 14 118 15 [1,3,0,13,10,0,7,5,0,11,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step163220 : Forces 14 118 15 [1,3,14,13,10,0,7,5,0,11,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163221 : Forces 14 118 15 [1,3,0,13,10,14,7,5,0,11,9,6,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step163222 : Forces 14 118 15 [1,3,0,13,10,0,7,5,14,11,9,6,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step137062 : Forces 14 118 14 [1,3,0,13,10,0,7,5,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step163219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163220⟩, True.intro⟩, True.intro⟩, step163221⟩, True.intro⟩, True.intro⟩, step163222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137063 : Forces 14 118 14 [1,3,0,0,10,13,7,5,0,11,9,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step137064 : Forces 14 118 14 [1,3,0,0,10,0,7,5,13,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step94643 : Forces 14 118 13 [1,3,0,0,10,0,7,5,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step137060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137061⟩, step137062⟩, True.intro⟩, step137063⟩, True.intro⟩, True.intro⟩, step137064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54675 : Forces 14 118 12 [1,3,0,0,10,0,7,5,0,11,9,6,2] [] Required := by
  refine advance 6 8 ?_ step94643
  decide +kernel

theorem step29605 : Forces 14 118 11 [1,3,0,0,10,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step54670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54671⟩, step54672⟩, True.intro⟩, step54673⟩, True.intro⟩, True.intro⟩, step54674⟩, step54675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29606 : Forces 14 118 11 [1,3,0,0,0,10,7,5,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step29607 : Forces 14 118 11 [1,3,0,0,0,0,7,5,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step29608 : Forces 14 118 11 [1,3,0,0,0,0,7,5,0,10,9,6,2] [] Required := by
  refine priced 9999 [(227,p 0x1b35281693934512c518828c2),(1250,p 0x1529281293913cb24418820c2),(114,p 0x1529281293913cb24318818c2),(909,p 0x6962108)] ?_
  decide +kernel

theorem step15925 : Forces 14 118 10 [1,3,0,0,0,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step29602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29603⟩, step29604⟩, step29605⟩, step29606⟩, True.intro⟩, True.intro⟩, step29607⟩, step29608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15926 : Forces 14 118 10 [1,3,0,0,0,0,0,5,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step15927 : Forces 14 118 10 [1,3,9,0,0,0,0,5,7,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

end Pure14L118
