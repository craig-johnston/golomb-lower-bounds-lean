import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7610 : Forces 14 118 9 [1,3,0,0,0,0,6,5,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step7611 : Forces 14 118 9 [1,3,8,0,0,0,6,5,0,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step29266 : Forces 14 118 11 [1,3,0,8,0,0,6,5,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step29267 : Forces 14 118 11 [1,3,10,8,0,0,6,5,0,0,0,7,2] [] Required := by
  refine priced 10000 [(110,p 0x6db54a4a0524e4d118a40a51852882942),(663,p 0x6db54a4a04a4e44f18a40a51852882942),(56,p 0xdb6a94940949c89e3148),(552,p 0xdb6a94940949c89a2948),(111,p 0xdaea94940949c89a2948),(276,p 0xdaaa92940949c89a2948),(166,p 0xbaaa92940949c8962948),(276,p 0x1755325281e294a)] ?_
  decide +kernel

theorem step29268 : Forces 14 118 11 [1,3,0,8,10,0,6,5,0,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x6db6cb4a0524e4c831441882c518828c2),(556,p 0x6db5ca4a0524e4c831439882c518828c2),(185,p 0x6db5ca4a0524e44731439882c518828c2),(185,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step29269 : Forces 14 118 11 [1,3,0,8,0,10,6,5,0,0,0,7,2] [] Required := by
  refine priced 73 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(4,p 0x6db5ca4a04a4e252622394824418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x36baa525025271e314824418820c2)] ?_
  decide +kernel

theorem step93676 : Forces 14 118 13 [1,3,0,8,0,0,6,5,10,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step93677 : Forces 14 118 13 [1,3,12,8,0,0,6,5,10,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step93678 : Forces 14 118 13 [1,3,0,8,12,0,6,5,10,0,0,7,2] [] Required := by
  refine priced 9999 [(222,p 0x36d9aa48c5205a8e4c831439882c518828c2),(889,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step93679 : Forces 14 118 13 [1,3,0,8,0,12,6,5,10,0,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x1b6cb5245290294722394824418820c2),(834,p 0xdae529229481e314824418820c2)] ?_
  decide +kernel

theorem step93680 : Forces 14 118 13 [1,3,0,8,0,0,6,5,10,12,0,7,2] [] Required := by
  refine priced 9999 [(444,p 0x366ad435691ab40b59caa641482c518828c2),(223,p 0xd9ab50b5a49a239482c518828c2),(666,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step93681 : Forces 14 118 13 [1,3,0,8,0,0,6,5,10,0,12,7,2] [] Required := by
  refine collision 6 9 10 13 21 ?_
  decide +kernel

theorem step54012 : Forces 14 118 12 [1,3,0,8,0,0,6,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step93676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93677⟩, True.intro⟩, step93678⟩, step93679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93680⟩, step93681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29270 : Forces 14 118 11 [1,3,0,8,0,0,6,5,10,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step54012
  decide +kernel

theorem step93682 : Forces 14 118 13 [1,3,0,8,0,0,6,5,0,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step93683 : Forces 14 118 13 [1,3,12,8,0,0,6,5,0,10,0,7,2] [] Required := by
  refine priced 10000 [(588,p 0x366ad45ca4a0524e4d11ca40a51852882942),(588,p 0x6cd5a8a94940949c89e3148),(589,p 0x6cb5a8a92940949c7962948)] ?_
  decide +kernel

theorem step93684 : Forces 14 118 13 [1,3,0,8,12,0,6,5,0,10,0,7,2] [] Required := by
  refine priced 9999 [(444,p 0x366ad46cb4a0524e4c831441882c518828c2),(445,p 0x366ad45ca4a0524e4c831439882c518828c2),(222,p 0x366ad45ca4a0524e44831431882c518828c2)] ?_
  decide +kernel

theorem step93685 : Forces 14 118 13 [1,3,0,8,0,12,6,5,0,10,0,7,2] [] Required := by
  refine priced 10002 [(196,p 0x366ad45ca4a0524e25262239482c518828c2),(392,p 0x366ad45ca4a0524e252622394824418820c2),(196,p 0x366ad454a4a0524e252622394824418820c2),(785,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step93686 : Forces 14 118 13 [1,3,0,8,0,0,6,5,12,10,0,7,2] [] Required := by
  refine priced 9999 [(444,p 0x366ad435691ab40b59caa641482c518828c2),(223,p 0xd9ab50b5a49a239482c518828c2),(666,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step136383 : Forces 14 118 14 [1,3,0,8,0,0,6,5,0,10,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step136384 : Forces 14 118 14 [1,3,13,8,0,0,6,5,0,10,12,7,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step136385 : Forces 14 118 14 [1,3,0,8,13,0,6,5,0,10,12,7,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step136386 : Forces 14 118 14 [1,3,0,8,0,13,6,5,0,10,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step136387 : Forces 14 118 14 [1,3,0,8,0,0,6,5,13,10,12,7,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step93687 : Forces 14 118 13 [1,3,0,8,0,0,6,5,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step136383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136384⟩, True.intro⟩, step136385⟩, step136386⟩, True.intro⟩, True.intro⟩, step136387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54013 : Forces 14 118 12 [1,3,0,8,0,0,6,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step93682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93683⟩, True.intro⟩, step93684⟩, step93685⟩, True.intro⟩, True.intro⟩, step93686⟩, True.intro⟩, step93687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29271 : Forces 14 118 11 [1,3,0,8,0,0,6,5,0,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step54013
  decide +kernel

theorem step93688 : Forces 14 118 13 [1,3,0,8,0,0,6,5,0,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step93689 : Forces 14 118 13 [1,3,12,8,0,0,6,5,0,0,10,7,2] [] Required := by
  refine priced 11 [(1,p 0x1b54a4a04a4e44f14a40a51852882942),(2,p 0x2e992940949c7962948)] ?_
  decide +kernel

theorem step136388 : Forces 14 118 14 [1,3,0,8,12,0,6,5,0,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136389 : Forces 14 118 14 [1,3,13,8,12,0,6,5,0,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136390 : Forces 14 118 14 [1,3,0,8,12,13,6,5,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step162817 : Forces 14 118 15 [1,3,0,8,12,0,6,5,13,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162818 : Forces 14 118 15 [1,3,14,8,12,0,6,5,13,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162819 : Forces 14 118 15 [1,3,0,8,12,14,6,5,13,0,10,7,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step162820 : Forces 14 118 15 [1,3,0,8,12,0,6,5,13,14,10,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step136391 : Forces 14 118 14 [1,3,0,8,12,0,6,5,13,0,10,7,2] [] Required := by
  refine splitGap ?_ step162817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162818⟩, True.intro⟩, True.intro⟩, step162819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162821 : Forces 14 118 15 [1,3,0,8,12,0,6,5,0,13,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162822 : Forces 14 118 15 [1,3,14,8,12,0,6,5,0,13,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162823 : Forces 14 118 15 [1,3,0,8,12,14,6,5,0,13,10,7,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step162824 : Forces 14 118 15 [1,3,0,8,12,0,6,5,14,13,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step136392 : Forces 14 118 14 [1,3,0,8,12,0,6,5,0,13,10,7,2] [] Required := by
  refine splitGap ?_ step162821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162822⟩, True.intro⟩, True.intro⟩, step162823⟩, True.intro⟩, True.intro⟩, step162824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93690 : Forces 14 118 13 [1,3,0,8,12,0,6,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step136388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136389⟩, True.intro⟩, True.intro⟩, step136390⟩, True.intro⟩, True.intro⟩, step136391⟩, step136392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136393 : Forces 14 118 14 [1,3,0,8,0,12,6,5,0,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step136394 : Forces 14 118 14 [1,3,13,8,0,12,6,5,0,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162825 : Forces 14 118 15 [1,3,0,8,13,12,6,5,0,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step162826 : Forces 14 118 15 [1,3,14,8,13,12,6,5,0,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162827 : Forces 14 118 15 [1,3,0,8,13,12,6,5,14,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step162828 : Forces 14 118 15 [1,3,0,8,13,12,6,5,0,14,10,7,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step136395 : Forces 14 118 14 [1,3,0,8,13,12,6,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step162825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162827⟩, step162828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136396 : Forces 14 118 14 [1,3,0,8,0,12,6,5,13,0,10,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step136397 : Forces 14 118 14 [1,3,0,8,0,12,6,5,0,13,10,7,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step93691 : Forces 14 118 13 [1,3,0,8,0,12,6,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step136393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136394⟩, True.intro⟩, step136395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136396⟩, step136397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93692 : Forces 14 118 13 [1,3,0,8,0,0,6,5,12,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step136398 : Forces 14 118 14 [1,3,0,8,0,0,6,5,0,12,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step136399 : Forces 14 118 14 [1,3,13,8,0,0,6,5,0,12,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162829 : Forces 14 118 15 [1,3,0,8,13,0,6,5,0,12,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162830 : Forces 14 118 15 [1,3,14,8,13,0,6,5,0,12,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174543 : Forces 14 118 16 [1,3,0,8,13,14,6,5,0,12,10,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step174544 : Forces 14 118 16 [1,3,15,8,13,14,6,5,0,12,10,7,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174545 : Forces 14 118 16 [1,3,0,8,13,14,6,5,15,12,10,7,2] [] Required := by
  refine collision 3 8 8 13 46 ?_
  decide +kernel

theorem step162831 : Forces 14 118 15 [1,3,0,8,13,14,6,5,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step174543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162832 : Forces 14 118 15 [1,3,0,8,13,0,6,5,14,12,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step136400 : Forces 14 118 14 [1,3,0,8,13,0,6,5,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step162829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162830⟩, True.intro⟩, True.intro⟩, step162831⟩, True.intro⟩, True.intro⟩, step162832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136401 : Forces 14 118 14 [1,3,0,8,0,13,6,5,0,12,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step136402 : Forces 14 118 14 [1,3,0,8,0,0,6,5,13,12,10,7,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step93693 : Forces 14 118 13 [1,3,0,8,0,0,6,5,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step136398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136399⟩, True.intro⟩, step136400⟩, step136401⟩, True.intro⟩, True.intro⟩, step136402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54014 : Forces 14 118 12 [1,3,0,8,0,0,6,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step93688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93689⟩, True.intro⟩, step93690⟩, step93691⟩, True.intro⟩, True.intro⟩, step93692⟩, step93693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29272 : Forces 14 118 11 [1,3,0,8,0,0,6,5,0,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step54014
  decide +kernel

theorem step15699 : Forces 14 118 10 [1,3,0,8,0,0,6,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step29266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29267⟩, True.intro⟩, step29268⟩, step29269⟩, True.intro⟩, True.intro⟩, step29270⟩, step29271⟩, step29272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7612 : Forces 14 118 9 [1,3,0,8,0,0,6,5,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15699
  decide +kernel

theorem step29273 : Forces 14 118 11 [1,3,0,0,8,0,6,5,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step29274 : Forces 14 118 11 [1,3,10,0,8,0,6,5,0,0,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0x6db5ca4a0524e44831468a41852082902),(417,p 0x6d75494a04a4e44731458841842082102),(417,p 0x32a9294863182108),(1666,p 0x175494a4318c)] ?_
  decide +kernel

theorem step29275 : Forces 14 118 11 [1,3,0,10,8,0,6,5,0,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x6db6cb4a0524e4c831441882c518828c2),(556,p 0x6db5ca4a0524e4c831439882c518828c2),(185,p 0x6db5ca4a0524e44731439882c518828c2),(185,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step29276 : Forces 14 118 11 [1,3,0,0,8,10,6,5,0,0,0,7,2] [] Required := by
  refine priced 9997 [(190,p 0x6db6cd4a06a4e2d2614929344818840c2),(858,p 0x1b6d5292812938d24418820c2),(381,p 0x1b5d5252812938b1c318818c2),(95,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step93694 : Forces 14 118 13 [1,3,0,0,8,0,6,5,10,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step93695 : Forces 14 118 13 [1,3,12,0,8,0,6,5,10,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step93696 : Forces 14 118 13 [1,3,0,12,8,0,6,5,10,0,0,7,2] [] Required := by
  refine priced 9999 [(222,p 0x36d9aa48c5205a8e4c831439882c518828c2),(889,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step93697 : Forces 14 118 13 [1,3,0,0,8,12,6,5,10,0,0,7,2] [] Required := by
  refine priced 9999 [(204,p 0x36d9aa48d5206a8e294614a29344718838c2),(408,p 0xdb65a92294814a38f2c518828c2),(1021,p 0x6d5294914a40b1c318818c2)] ?_
  decide +kernel

theorem step93698 : Forces 14 118 13 [1,3,0,0,8,0,6,5,10,12,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356916b40b59ca92628f2c518828c2),(132,p 0x366ad4356916b40b59c990628d2c518828c2),(395,p 0xd9ab50b5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step93699 : Forces 14 118 13 [1,3,0,0,8,0,6,5,10,0,12,7,2] [] Required := by
  refine collision 6 9 10 13 21 ?_
  decide +kernel

theorem step54015 : Forces 14 118 12 [1,3,0,0,8,0,6,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step93694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93695⟩, step93696⟩, True.intro⟩, step93697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93698⟩, step93699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29277 : Forces 14 118 11 [1,3,0,0,8,0,6,5,10,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step54015
  decide +kernel

theorem step93700 : Forces 14 118 13 [1,3,0,0,8,0,6,5,0,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step93701 : Forces 14 118 13 [1,3,12,0,8,0,6,5,0,10,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e44831468a41852082902),(1053,p 0x366ad454a4a0524e44831458841842082102)] ?_
  decide +kernel

theorem step93702 : Forces 14 118 13 [1,3,0,12,8,0,6,5,0,10,0,7,2] [] Required := by
  refine priced 9999 [(444,p 0x366ad46cb4a0524e4c831441882c518828c2),(445,p 0x366ad45ca4a0524e4c831439882c518828c2),(222,p 0x366ad45ca4a0524e44831431882c518828c2)] ?_
  decide +kernel

theorem step93703 : Forces 14 118 13 [1,3,0,0,8,12,6,5,0,10,0,7,2] [] Required := by
  refine priced 10002 [(270,p 0x1b356a2e5250292712930f2c418820c2),(541,p 0x1b356a2a5250292712930d2c418820c2),(540,p 0xd9ab515292812938d24418820c2),(271,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step93704 : Forces 14 118 13 [1,3,0,0,8,0,6,5,12,10,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356916b40b59ca92628f2c518828c2),(132,p 0x366ad4356916b40b59c990628d2c518828c2),(395,p 0xd9ab50b5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step136403 : Forces 14 118 14 [1,3,0,0,8,0,6,5,0,10,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step136404 : Forces 14 118 14 [1,3,13,0,8,0,6,5,0,10,12,7,2] [] Required := by
  refine priced 10002 [(323,p 0x5ca4a0524e44831468a41852082902),(645,p 0x5ca4a0524e44831458a41842082102),(645,p 0x54a4a04a4e44831458841842082102)] ?_
  decide +kernel

theorem step136405 : Forces 14 118 14 [1,3,0,13,8,0,6,5,0,10,12,7,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step136406 : Forces 14 118 14 [1,3,0,0,8,13,6,5,0,10,12,7,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step136407 : Forces 14 118 14 [1,3,0,0,8,0,6,5,13,10,12,7,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step93705 : Forces 14 118 13 [1,3,0,0,8,0,6,5,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step136403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136404⟩, step136405⟩, True.intro⟩, step136406⟩, True.intro⟩, True.intro⟩, step136407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54016 : Forces 14 118 12 [1,3,0,0,8,0,6,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step93700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93701⟩, step93702⟩, True.intro⟩, step93703⟩, True.intro⟩, True.intro⟩, step93704⟩, True.intro⟩, step93705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29278 : Forces 14 118 11 [1,3,0,0,8,0,6,5,0,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step54016
  decide +kernel

theorem step93706 : Forces 14 118 13 [1,3,0,0,8,0,6,5,0,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step93707 : Forces 14 118 13 [1,3,12,0,8,0,6,5,0,0,10,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b54a4a04a4e44831458a41842082102),(1428,p 0x2a99294063182108)] ?_
  decide +kernel

theorem step136408 : Forces 14 118 14 [1,3,0,12,8,0,6,5,0,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136409 : Forces 14 118 14 [1,3,13,12,8,0,6,5,0,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136410 : Forces 14 118 14 [1,3,0,12,8,13,6,5,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step162833 : Forces 14 118 15 [1,3,0,12,8,0,6,5,13,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162834 : Forces 14 118 15 [1,3,14,12,8,0,6,5,13,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162835 : Forces 14 118 15 [1,3,0,12,8,14,6,5,13,0,10,7,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step162836 : Forces 14 118 15 [1,3,0,12,8,0,6,5,13,14,10,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step136411 : Forces 14 118 14 [1,3,0,12,8,0,6,5,13,0,10,7,2] [] Required := by
  refine splitGap ?_ step162833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162834⟩, True.intro⟩, True.intro⟩, step162835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162837 : Forces 14 118 15 [1,3,0,12,8,0,6,5,0,13,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162838 : Forces 14 118 15 [1,3,14,12,8,0,6,5,0,13,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162839 : Forces 14 118 15 [1,3,0,12,8,14,6,5,0,13,10,7,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step162840 : Forces 14 118 15 [1,3,0,12,8,0,6,5,14,13,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step136412 : Forces 14 118 14 [1,3,0,12,8,0,6,5,0,13,10,7,2] [] Required := by
  refine splitGap ?_ step162837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162838⟩, True.intro⟩, True.intro⟩, step162839⟩, True.intro⟩, True.intro⟩, step162840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93708 : Forces 14 118 13 [1,3,0,12,8,0,6,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step136408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136409⟩, True.intro⟩, True.intro⟩, step136410⟩, True.intro⟩, True.intro⟩, step136411⟩, step136412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93709 : Forces 14 118 13 [1,3,0,0,8,12,6,5,0,0,10,7,2] [] Required := by
  refine priced 3 [(1,p 0x5d3252812938b1c318818c2)] ?_
  decide +kernel

theorem step93710 : Forces 14 118 13 [1,3,0,0,8,0,6,5,12,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step136413 : Forces 14 118 14 [1,3,0,0,8,0,6,5,0,12,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step136414 : Forces 14 118 14 [1,3,13,0,8,0,6,5,0,12,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162841 : Forces 14 118 15 [1,3,0,13,8,0,6,5,0,12,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162842 : Forces 14 118 15 [1,3,14,13,8,0,6,5,0,12,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162843 : Forces 14 118 15 [1,3,0,13,8,14,6,5,0,12,10,7,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step162844 : Forces 14 118 15 [1,3,0,13,8,0,6,5,14,12,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step136415 : Forces 14 118 14 [1,3,0,13,8,0,6,5,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step162841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162842⟩, True.intro⟩, True.intro⟩, step162843⟩, True.intro⟩, True.intro⟩, step162844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136416 : Forces 14 118 14 [1,3,0,0,8,13,6,5,0,12,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step136417 : Forces 14 118 14 [1,3,0,0,8,0,6,5,13,12,10,7,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step93711 : Forces 14 118 13 [1,3,0,0,8,0,6,5,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step136413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136414⟩, step136415⟩, True.intro⟩, step136416⟩, True.intro⟩, True.intro⟩, step136417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54017 : Forces 14 118 12 [1,3,0,0,8,0,6,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step93706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93707⟩, step93708⟩, True.intro⟩, step93709⟩, True.intro⟩, True.intro⟩, step93710⟩, step93711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29279 : Forces 14 118 11 [1,3,0,0,8,0,6,5,0,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step54017
  decide +kernel

theorem step15700 : Forces 14 118 10 [1,3,0,0,8,0,6,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step29273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29274⟩, step29275⟩, True.intro⟩, step29276⟩, True.intro⟩, True.intro⟩, step29277⟩, step29278⟩, step29279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7613 : Forces 14 118 9 [1,3,0,0,8,0,6,5,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15700
  decide +kernel

theorem step7614 : Forces 14 118 9 [1,3,0,0,0,8,6,5,0,0,0,7,2] [] Required := by
  refine priced 9999 [(183,p 0xdb6b94940a49c524c44d24418820c2),(639,p 0xdb6a94940949c4a4c44d24418820c2),(228,p 0xdb2a94940949c4a4c44d24418820c2),(92,p 0x6d954a4a04a4e44d24418820c2),(456,p 0x6d954a4a04a4e3cd24418820c2),(91,p 0x36caa4a503cd1c318818c2),(137,p 0x1b5c94a479218c6)] ?_
  decide +kernel

theorem step7615 : Forces 14 118 9 [1,3,0,0,0,0,6,5,8,0,0,7,2] [] Required := by
  refine priced 100 [(1,p 0xdb66a92354816a3954d134518828c2),(1,p 0xdb66a922d4816a3934d12c518828c2),(6,p 0xdb662922d4814a39344f2c518828c2),(1,p 0x6d7294914a41134b24418820c2),(3,p 0x36a94a49134b24318818c2),(3,p 0xd94a50f2c91c318818c2)] ?_
  decide +kernel

theorem step7616 : Forces 14 118 9 [1,3,0,0,0,0,6,5,0,8,0,7,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step29280 : Forces 14 118 11 [1,3,0,0,0,0,6,5,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d2814939344f34518828c2),(2,p 0x6d529281293913cd24418820c2),(2,p 0x2a992940f3491c318818c2)] ?_
  decide +kernel

theorem step29281 : Forces 14 118 11 [1,3,10,0,0,0,6,5,0,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a46962108)] ?_
  decide +kernel

theorem step93712 : Forces 14 118 13 [1,3,0,10,0,0,6,5,0,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step93713 : Forces 14 118 13 [1,3,12,10,0,0,6,5,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136418 : Forces 14 118 14 [1,3,0,10,12,0,6,5,0,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136419 : Forces 14 118 14 [1,3,13,10,12,0,6,5,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162845 : Forces 14 118 15 [1,3,0,10,12,13,6,5,0,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step162846 : Forces 14 118 15 [1,3,14,10,12,13,6,5,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162847 : Forces 14 118 15 [1,3,0,10,12,13,6,5,14,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step162848 : Forces 14 118 15 [1,3,0,10,12,13,6,5,0,14,8,7,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step136420 : Forces 14 118 14 [1,3,0,10,12,13,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step162845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162847⟩, step162848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162849 : Forces 14 118 15 [1,3,0,10,12,0,6,5,13,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162850 : Forces 14 118 15 [1,3,14,10,12,0,6,5,13,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181273 : Forces 14 118 17 [1,3,0,10,12,14,6,5,13,0,8,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181274 : Forces 14 118 17 [1,3,16,10,12,14,6,5,13,0,8,7,2] [] Required := by
  refine collision 2 5 5 9 38 ?_
  decide +kernel

theorem step181275 : Forces 14 118 17 [1,3,0,10,12,14,6,5,13,16,8,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step174546 : Forces 14 118 16 [1,3,0,10,12,14,6,5,13,0,8,7,2] [] Required := by
  refine splitGap ?_ step181273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162851 : Forces 14 118 15 [1,3,0,10,12,14,6,5,13,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step174546
  decide +kernel

theorem step162852 : Forces 14 118 15 [1,3,0,10,12,0,6,5,13,14,8,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step136421 : Forces 14 118 14 [1,3,0,10,12,0,6,5,13,0,8,7,2] [] Required := by
  refine splitGap ?_ step162849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162850⟩, True.intro⟩, True.intro⟩, step162851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162853 : Forces 14 118 15 [1,3,0,10,12,0,6,5,0,13,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162854 : Forces 14 118 15 [1,3,14,10,12,0,6,5,0,13,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181276 : Forces 14 118 17 [1,3,0,10,12,14,6,5,0,13,8,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step181277 : Forces 14 118 17 [1,3,16,10,12,14,6,5,0,13,8,7,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step181278 : Forces 14 118 17 [1,3,0,10,12,14,6,5,16,13,8,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step174547 : Forces 14 118 16 [1,3,0,10,12,14,6,5,0,13,8,7,2] [] Required := by
  refine splitGap ?_ step181276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162855 : Forces 14 118 15 [1,3,0,10,12,14,6,5,0,13,8,7,2] [] Required := by
  refine advance 10 12 ?_ step174547
  decide +kernel

theorem step162856 : Forces 14 118 15 [1,3,0,10,12,0,6,5,14,13,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step136422 : Forces 14 118 14 [1,3,0,10,12,0,6,5,0,13,8,7,2] [] Required := by
  refine splitGap ?_ step162853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162854⟩, True.intro⟩, True.intro⟩, step162855⟩, True.intro⟩, True.intro⟩, step162856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93714 : Forces 14 118 13 [1,3,0,10,12,0,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step136418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136419⟩, True.intro⟩, True.intro⟩, step136420⟩, True.intro⟩, True.intro⟩, step136421⟩, step136422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136423 : Forces 14 118 14 [1,3,0,10,0,12,6,5,0,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step136424 : Forces 14 118 14 [1,3,13,10,0,12,6,5,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136425 : Forces 14 118 14 [1,3,0,10,13,12,6,5,0,0,8,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step136426 : Forces 14 118 14 [1,3,0,10,0,12,6,5,13,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step136427 : Forces 14 118 14 [1,3,0,10,0,12,6,5,0,13,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x2e5250252722314824418820c2)] ?_
  decide +kernel

theorem step93715 : Forces 14 118 13 [1,3,0,10,0,12,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step136423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136424⟩, True.intro⟩, step136425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136426⟩, step136427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93716 : Forces 14 118 13 [1,3,0,10,0,0,6,5,12,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step93717 : Forces 14 118 13 [1,3,0,10,0,0,6,5,0,12,8,7,2] [] Required := by
  refine priced 33 [(1,p 0xd98940b49c9a241482c518828c2),(4,p 0xa94940949c89e294824418820c2),(3,p 0x1a294a)] ?_
  decide +kernel

theorem step54018 : Forces 14 118 12 [1,3,0,10,0,0,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step93712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93713⟩, True.intro⟩, step93714⟩, step93715⟩, True.intro⟩, True.intro⟩, step93716⟩, step93717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29282 : Forces 14 118 11 [1,3,0,10,0,0,6,5,0,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step54018
  decide +kernel

theorem step93718 : Forces 14 118 13 [1,3,0,0,10,0,6,5,0,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step93719 : Forces 14 118 13 [1,3,12,0,10,0,6,5,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136428 : Forces 14 118 14 [1,3,0,12,10,0,6,5,0,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136429 : Forces 14 118 14 [1,3,13,12,10,0,6,5,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162857 : Forces 14 118 15 [1,3,0,12,10,13,6,5,0,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step162858 : Forces 14 118 15 [1,3,14,12,10,13,6,5,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162859 : Forces 14 118 15 [1,3,0,12,10,13,6,5,14,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step162860 : Forces 14 118 15 [1,3,0,12,10,13,6,5,0,14,8,7,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step136430 : Forces 14 118 14 [1,3,0,12,10,13,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step162857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162859⟩, step162860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162861 : Forces 14 118 15 [1,3,0,12,10,0,6,5,13,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162862 : Forces 14 118 15 [1,3,14,12,10,0,6,5,13,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162863 : Forces 14 118 15 [1,3,0,12,10,14,6,5,13,0,8,7,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step162864 : Forces 14 118 15 [1,3,0,12,10,0,6,5,13,14,8,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step136431 : Forces 14 118 14 [1,3,0,12,10,0,6,5,13,0,8,7,2] [] Required := by
  refine splitGap ?_ step162861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162862⟩, True.intro⟩, True.intro⟩, step162863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162865 : Forces 14 118 15 [1,3,0,12,10,0,6,5,0,13,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162866 : Forces 14 118 15 [1,3,14,12,10,0,6,5,0,13,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162867 : Forces 14 118 15 [1,3,0,12,10,14,6,5,0,13,8,7,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step162868 : Forces 14 118 15 [1,3,0,12,10,0,6,5,14,13,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step136432 : Forces 14 118 14 [1,3,0,12,10,0,6,5,0,13,8,7,2] [] Required := by
  refine splitGap ?_ step162865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162866⟩, True.intro⟩, True.intro⟩, step162867⟩, True.intro⟩, True.intro⟩, step162868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93720 : Forces 14 118 13 [1,3,0,12,10,0,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step136428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136429⟩, True.intro⟩, True.intro⟩, step136430⟩, True.intro⟩, True.intro⟩, step136431⟩, step136432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93721 : Forces 14 118 13 [1,3,0,0,10,12,6,5,0,0,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x5d3252812938b1c318818c2)] ?_
  decide +kernel

theorem step93722 : Forces 14 118 13 [1,3,0,0,10,0,6,5,12,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step136433 : Forces 14 118 14 [1,3,0,0,10,0,6,5,0,12,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step136434 : Forces 14 118 14 [1,3,13,0,10,0,6,5,0,12,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162869 : Forces 14 118 15 [1,3,0,13,10,0,6,5,0,12,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162870 : Forces 14 118 15 [1,3,14,13,10,0,6,5,0,12,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162871 : Forces 14 118 15 [1,3,0,13,10,14,6,5,0,12,8,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step162872 : Forces 14 118 15 [1,3,0,13,10,0,6,5,14,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step136435 : Forces 14 118 14 [1,3,0,13,10,0,6,5,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step162869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162870⟩, True.intro⟩, True.intro⟩, step162871⟩, True.intro⟩, True.intro⟩, step162872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136436 : Forces 14 118 14 [1,3,0,0,10,13,6,5,0,12,8,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step136437 : Forces 14 118 14 [1,3,0,0,10,0,6,5,13,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step93723 : Forces 14 118 13 [1,3,0,0,10,0,6,5,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step136433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136434⟩, step136435⟩, True.intro⟩, step136436⟩, True.intro⟩, True.intro⟩, step136437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54019 : Forces 14 118 12 [1,3,0,0,10,0,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step93718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93719⟩, step93720⟩, True.intro⟩, step93721⟩, True.intro⟩, True.intro⟩, step93722⟩, step93723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29283 : Forces 14 118 11 [1,3,0,0,10,0,6,5,0,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step54019
  decide +kernel

theorem step29284 : Forces 14 118 11 [1,3,0,0,0,10,6,5,0,0,8,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a503491c318818c2),(3334,p 0x152529162108)] ?_
  decide +kernel

theorem step29285 : Forces 14 118 11 [1,3,0,0,0,0,6,5,10,0,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step29286 : Forces 14 118 11 [1,3,0,0,0,0,6,5,0,10,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x1729281293913cb24418820c2),(1,p 0x1525281293913cb24318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step15701 : Forces 14 118 10 [1,3,0,0,0,0,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step29280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29281⟩, step29282⟩, step29283⟩, step29284⟩, True.intro⟩, True.intro⟩, step29285⟩, step29286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7617 : Forces 14 118 9 [1,3,0,0,0,0,6,5,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step15701
  decide +kernel

theorem step3254 : Forces 14 118 8 [1,3,0,0,0,0,6,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step7610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7611⟩, step7612⟩, step7613⟩, step7614⟩, True.intro⟩, True.intro⟩, step7615⟩, step7616⟩, step7617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3255 : Forces 14 118 8 [1,3,0,0,0,0,0,5,6,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd5245a9055344f34518828c2),(2,p 0x6db6ca52452904d13cd24418820c2),(2,p 0xdb6529444f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3256 : Forces 14 118 8 [1,3,7,0,0,0,0,5,6,0,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step3257 : Forces 14 118 8 [1,3,0,7,0,0,0,5,6,0,0,0,2] [] Required := by
  refine priced 10005 [(556,p 0x36db66a9235482e9a6414834618830c2),(555,p 0x36dae529229482689a294824418820c2),(556,p 0x325ad6)] ?_
  decide +kernel

theorem step3258 : Forces 14 118 8 [1,3,0,0,7,0,0,5,6,0,0,0,2] [] Required := by
  refine priced 9999 [(62,p 0x36db66a9235482e992629134618830c2),(61,p 0x36db66a9235482a992629134618830c2),(124,p 0x36db66a9235482a992628f34618830c2),(62,p 0x36db66a9231482a992628f34618830c2),(555,p 0x36db662922d482a992628d2c518828c2),(432,p 0x6db294a2268c628b1c318818c2)] ?_
  decide +kernel

end Pure14L118
