import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33132 : Forces 13 101 9 [1,3,0,7,6,0,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831439882c518828c2),(1,p 0xcb262924d3447314318824418820c2),(1,p 0x19314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step33133 : Forces 13 101 9 [1,3,8,7,6,0,0,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step71108 : Forces 13 101 10 [1,3,0,7,6,8,0,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step71109 : Forces 13 101 10 [1,3,9,7,6,8,0,0,5,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step129134 : Forces 13 101 11 [1,3,0,7,6,8,9,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step129135 : Forces 13 101 11 [1,3,10,7,6,8,9,0,5,0,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step129136 : Forces 13 101 11 [1,3,0,7,6,8,9,10,5,0,0,2] [] Required := by
  refine priced 10002 [(247,p 0x32c98a48c520628e34618830c2),(123,p 0x1964c524629034618830c2),(247,p 0x1964c524629034518828c2),(618,p 0xcb262922c318818c2)] ?_
  decide +kernel

theorem step129137 : Forces 13 101 11 [1,3,0,7,6,8,9,0,5,10,0,2] [] Required := by
  refine priced 5002 [(278,p 0x19316a18b4992907148309414420834618830c2),(185,p 0x64c5a862d254941c420c2c518828c2)] ?_
  decide +kernel

theorem step203864 : Forces 13 101 12 [1,3,0,7,6,8,9,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step203865 : Forces 13 101 12 [1,3,11,7,6,8,9,0,5,0,10,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step203866 : Forces 13 101 12 [1,3,0,7,6,8,9,11,5,0,10,2] [] Required := by
  refine priced 9999 [(577,p 0x19314918a40c51c528c34618830c2),(192,p 0xc98a48c520528e2c418820c2),(577,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step203867 : Forces 13 101 12 [1,3,0,7,6,8,9,0,5,11,10,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step129138 : Forces 13 101 11 [1,3,0,7,6,8,9,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step203864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203866⟩, True.intro⟩, step203867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71110 : Forces 13 101 10 [1,3,0,7,6,8,9,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129136⟩, True.intro⟩, step129137⟩, step129138⟩, True.intro⟩
  decide +kernel

theorem step71111 : Forces 13 101 10 [1,3,0,7,6,8,0,9,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step71112 : Forces 13 101 10 [1,3,0,7,6,8,0,0,5,9,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step129139 : Forces 13 101 11 [1,3,0,7,6,8,0,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step129140 : Forces 13 101 11 [1,3,10,7,6,8,0,0,5,0,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step294631 : Forces 13 101 13 [1,3,0,7,6,8,10,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294632 : Forces 13 101 13 [1,3,12,7,6,8,10,0,5,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step294633 : Forces 13 101 13 [1,3,0,7,6,8,10,12,5,0,9,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step294634 : Forces 13 101 13 [1,3,0,7,6,8,10,0,5,12,9,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step203868 : Forces 13 101 12 [1,3,0,7,6,8,10,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294633⟩, True.intro⟩, step294634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129141 : Forces 13 101 11 [1,3,0,7,6,8,10,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203868
  decide +kernel

theorem step129142 : Forces 13 101 11 [1,3,0,7,6,8,0,10,5,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step129143 : Forces 13 101 11 [1,3,0,7,6,8,0,0,5,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step71113 : Forces 13 101 10 [1,3,0,7,6,8,0,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129141⟩, step129142⟩, True.intro⟩, step129143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33134 : Forces 13 101 9 [1,3,0,7,6,8,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71110⟩, step71111⟩, True.intro⟩, step71112⟩, step71113⟩, True.intro⟩
  decide +kernel

theorem step71114 : Forces 13 101 10 [1,3,0,7,6,0,8,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step71115 : Forces 13 101 10 [1,3,9,7,6,0,8,0,5,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step129144 : Forces 13 101 11 [1,3,0,7,6,9,8,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step129145 : Forces 13 101 11 [1,3,10,7,6,9,8,0,5,0,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step129146 : Forces 13 101 11 [1,3,0,7,6,9,8,10,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129147 : Forces 13 101 11 [1,3,0,7,6,9,8,0,5,10,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step203869 : Forces 13 101 12 [1,3,0,7,6,9,8,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step203870 : Forces 13 101 12 [1,3,11,7,6,9,8,0,5,0,10,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step203871 : Forces 13 101 12 [1,3,0,7,6,9,8,11,5,0,10,2] [] Required := by
  refine priced 9999 [(577,p 0x19314918a40c51c528c34618830c2),(192,p 0xc98a48c520528e2c418820c2),(577,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step203872 : Forces 13 101 12 [1,3,0,7,6,9,8,0,5,11,10,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step129148 : Forces 13 101 11 [1,3,0,7,6,9,8,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step203869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203871⟩, True.intro⟩, step203872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71116 : Forces 13 101 10 [1,3,0,7,6,9,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129146⟩, True.intro⟩, step129147⟩, step129148⟩, True.intro⟩
  decide +kernel

theorem step71117 : Forces 13 101 10 [1,3,0,7,6,0,8,9,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step129149 : Forces 13 101 11 [1,3,0,7,6,0,8,0,5,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129150 : Forces 13 101 11 [1,3,10,7,6,0,8,0,5,9,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step203873 : Forces 13 101 12 [1,3,0,7,6,10,8,0,5,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203874 : Forces 13 101 12 [1,3,11,7,6,10,8,0,5,9,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step203875 : Forces 13 101 12 [1,3,0,7,6,10,8,11,5,9,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step203876 : Forces 13 101 12 [1,3,0,7,6,10,8,0,5,9,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step129151 : Forces 13 101 11 [1,3,0,7,6,10,8,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step203873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203875⟩, True.intro⟩, True.intro⟩, step203876⟩, True.intro⟩
  decide +kernel

theorem step129152 : Forces 13 101 11 [1,3,0,7,6,0,8,10,5,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step203877 : Forces 13 101 12 [1,3,0,7,6,0,8,0,5,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step203878 : Forces 13 101 12 [1,3,11,7,6,0,8,0,5,9,10,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step203879 : Forces 13 101 12 [1,3,0,7,6,11,8,0,5,9,10,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step203880 : Forces 13 101 12 [1,3,0,7,6,0,8,11,5,9,10,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step129153 : Forces 13 101 11 [1,3,0,7,6,0,8,0,5,9,10,2] [] Required := by
  refine splitGap ?_ step203877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203878⟩, True.intro⟩, True.intro⟩, step203879⟩, True.intro⟩, step203880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71118 : Forces 13 101 10 [1,3,0,7,6,0,8,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step129149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129150⟩, True.intro⟩, True.intro⟩, step129151⟩, True.intro⟩, step129152⟩, True.intro⟩, True.intro⟩, step129153⟩, True.intro⟩
  decide +kernel

theorem step129154 : Forces 13 101 11 [1,3,0,7,6,0,8,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129155 : Forces 13 101 11 [1,3,10,7,6,0,8,0,5,0,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step294635 : Forces 13 101 13 [1,3,0,7,6,10,8,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294636 : Forces 13 101 13 [1,3,12,7,6,10,8,0,5,0,9,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step294637 : Forces 13 101 13 [1,3,0,7,6,10,8,12,5,0,9,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step294638 : Forces 13 101 13 [1,3,0,7,6,10,8,0,5,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step203881 : Forces 13 101 12 [1,3,0,7,6,10,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294637⟩, True.intro⟩, step294638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129156 : Forces 13 101 11 [1,3,0,7,6,10,8,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203881
  decide +kernel

theorem step129157 : Forces 13 101 11 [1,3,0,7,6,0,8,10,5,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step294639 : Forces 13 101 13 [1,3,0,7,6,0,8,0,5,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294640 : Forces 13 101 13 [1,3,12,7,6,0,8,0,5,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step294641 : Forces 13 101 13 [1,3,0,7,6,12,8,0,5,10,9,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step294642 : Forces 13 101 13 [1,3,0,7,6,0,8,12,5,10,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step203882 : Forces 13 101 12 [1,3,0,7,6,0,8,0,5,10,9,2] [] Required := by
  refine splitGap ?_ step294639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294640⟩, True.intro⟩, True.intro⟩, step294641⟩, True.intro⟩, step294642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129158 : Forces 13 101 11 [1,3,0,7,6,0,8,0,5,10,9,2] [] Required := by
  refine advance 10 12 ?_ step203882
  decide +kernel

theorem step71119 : Forces 13 101 10 [1,3,0,7,6,0,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129155⟩, True.intro⟩, True.intro⟩, step129156⟩, True.intro⟩, step129157⟩, True.intro⟩, step129158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33135 : Forces 13 101 9 [1,3,0,7,6,0,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71115⟩, True.intro⟩, True.intro⟩, step71116⟩, True.intro⟩, step71117⟩, True.intro⟩, step71118⟩, step71119⟩, True.intro⟩
  decide +kernel

theorem step33136 : Forces 13 101 9 [1,3,0,7,6,0,0,8,5,0,0,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step33137 : Forces 13 101 9 [1,3,0,7,6,0,0,0,5,8,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step71120 : Forces 13 101 10 [1,3,0,7,6,0,0,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step71121 : Forces 13 101 10 [1,3,9,7,6,0,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step203883 : Forces 13 101 12 [1,3,0,7,6,9,0,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step203884 : Forces 13 101 12 [1,3,11,7,6,9,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step294643 : Forces 13 101 13 [1,3,0,7,6,9,11,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294644 : Forces 13 101 13 [1,3,12,7,6,9,11,0,5,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step415903 : Forces 13 101 15 [1,3,0,7,6,9,11,12,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415904 : Forces 13 101 15 [1,3,14,7,6,9,11,12,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step415905 : Forces 13 101 15 [1,3,0,7,6,9,11,12,5,14,8,2] [] Required := by
  refine collision 3 6 9 11 22 ?_
  decide +kernel

theorem step372730 : Forces 13 101 14 [1,3,0,7,6,9,11,12,5,0,8,2] [] Required := by
  refine splitGap ?_ step415903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294645 : Forces 13 101 13 [1,3,0,7,6,9,11,12,5,0,8,2] [] Required := by
  refine advance 3 5 ?_ step372730
  decide +kernel

theorem step294646 : Forces 13 101 13 [1,3,0,7,6,9,11,0,5,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step203885 : Forces 13 101 12 [1,3,0,7,6,9,11,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294645⟩, True.intro⟩, step294646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294647 : Forces 13 101 13 [1,3,0,7,6,9,0,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294648 : Forces 13 101 13 [1,3,12,7,6,9,0,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step294649 : Forces 13 101 13 [1,3,0,7,6,9,12,11,5,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step294650 : Forces 13 101 13 [1,3,0,7,6,9,0,11,5,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step203886 : Forces 13 101 12 [1,3,0,7,6,9,0,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step294647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294649⟩, True.intro⟩, True.intro⟩, step294650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294651 : Forces 13 101 13 [1,3,0,7,6,9,0,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step294652 : Forces 13 101 13 [1,3,12,7,6,9,0,0,5,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step294653 : Forces 13 101 13 [1,3,0,7,6,9,12,0,5,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step415906 : Forces 13 101 15 [1,3,0,7,6,9,0,12,5,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step415907 : Forces 13 101 15 [1,3,14,7,6,9,0,12,5,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step415908 : Forces 13 101 15 [1,3,0,7,6,9,14,12,5,11,8,2] [] Required := by
  refine collision 6 8 8 12 26 ?_
  decide +kernel

theorem step372731 : Forces 13 101 14 [1,3,0,7,6,9,0,12,5,11,8,2] [] Required := by
  refine splitGap ?_ step415906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294654 : Forces 13 101 13 [1,3,0,7,6,9,0,12,5,11,8,2] [] Required := by
  refine advance 3 5 ?_ step372731
  decide +kernel

theorem step203887 : Forces 13 101 12 [1,3,0,7,6,9,0,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step294651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294653⟩, step294654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129159 : Forces 13 101 11 [1,3,0,7,6,9,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step203883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203885⟩, step203886⟩, True.intro⟩, step203887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71122 : Forces 13 101 10 [1,3,0,7,6,9,0,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129159
  decide +kernel

theorem step203888 : Forces 13 101 12 [1,3,0,7,6,0,9,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step203889 : Forces 13 101 12 [1,3,11,7,6,0,9,0,5,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step294655 : Forces 13 101 13 [1,3,0,7,6,11,9,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294656 : Forces 13 101 13 [1,3,12,7,6,11,9,0,5,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step294657 : Forces 13 101 13 [1,3,0,7,6,11,9,12,5,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step294658 : Forces 13 101 13 [1,3,0,7,6,11,9,0,5,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step203890 : Forces 13 101 12 [1,3,0,7,6,11,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294657⟩, True.intro⟩, step294658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294659 : Forces 13 101 13 [1,3,0,7,6,0,9,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294660 : Forces 13 101 13 [1,3,12,7,6,0,9,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step294661 : Forces 13 101 13 [1,3,0,7,6,12,9,11,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step294662 : Forces 13 101 13 [1,3,0,7,6,0,9,11,5,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step203891 : Forces 13 101 12 [1,3,0,7,6,0,9,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step294659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294660⟩, True.intro⟩, True.intro⟩, step294661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294663 : Forces 13 101 13 [1,3,0,7,6,0,9,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294664 : Forces 13 101 13 [1,3,12,7,6,0,9,0,5,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step294665 : Forces 13 101 13 [1,3,0,7,6,12,9,0,5,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step294666 : Forces 13 101 13 [1,3,0,7,6,0,9,12,5,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step203892 : Forces 13 101 12 [1,3,0,7,6,0,9,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step294663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294664⟩, True.intro⟩, True.intro⟩, step294665⟩, True.intro⟩, step294666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129160 : Forces 13 101 11 [1,3,0,7,6,0,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step203888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203889⟩, True.intro⟩, True.intro⟩, step203890⟩, True.intro⟩, step203891⟩, True.intro⟩, step203892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71123 : Forces 13 101 10 [1,3,0,7,6,0,9,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129160
  decide +kernel

theorem step203893 : Forces 13 101 12 [1,3,0,7,6,0,0,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step203894 : Forces 13 101 12 [1,3,11,7,6,0,0,9,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step294667 : Forces 13 101 13 [1,3,0,7,6,11,0,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294668 : Forces 13 101 13 [1,3,12,7,6,11,0,9,5,0,8,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step294669 : Forces 13 101 13 [1,3,0,7,6,11,12,9,5,0,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step294670 : Forces 13 101 13 [1,3,0,7,6,11,0,9,5,12,8,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step203895 : Forces 13 101 12 [1,3,0,7,6,11,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294669⟩, True.intro⟩, True.intro⟩, step294670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294671 : Forces 13 101 13 [1,3,0,7,6,0,11,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294672 : Forces 13 101 13 [1,3,12,7,6,0,11,9,5,0,8,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step294673 : Forces 13 101 13 [1,3,0,7,6,12,11,9,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step294674 : Forces 13 101 13 [1,3,0,7,6,0,11,9,5,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step203896 : Forces 13 101 12 [1,3,0,7,6,0,11,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294672⟩, True.intro⟩, True.intro⟩, step294673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203897 : Forces 13 101 12 [1,3,0,7,6,0,0,9,5,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x154c731439882c518828c2)] ?_
  decide +kernel

theorem step129161 : Forces 13 101 11 [1,3,0,7,6,0,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step203893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203894⟩, True.intro⟩, True.intro⟩, step203895⟩, step203896⟩, True.intro⟩, True.intro⟩, step203897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71124 : Forces 13 101 10 [1,3,0,7,6,0,0,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129161
  decide +kernel

theorem step203898 : Forces 13 101 12 [1,3,0,7,6,0,0,0,5,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step203899 : Forces 13 101 12 [1,3,11,7,6,0,0,0,5,9,8,2] [] Required := by
  refine collision 2 5 8 12 24 ?_
  decide +kernel

theorem step203900 : Forces 13 101 12 [1,3,0,7,6,11,0,0,5,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step294675 : Forces 13 101 13 [1,3,0,7,6,0,11,0,5,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294676 : Forces 13 101 13 [1,3,12,7,6,0,11,0,5,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step437036 : Forces 13 101 16 [1,3,0,7,6,12,11,0,5,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step437037 : Forces 13 101 16 [1,3,15,7,6,12,11,0,5,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step437038 : Forces 13 101 16 [1,3,0,7,6,12,11,15,5,9,8,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step415909 : Forces 13 101 15 [1,3,0,7,6,12,11,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step437036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372732 : Forces 13 101 14 [1,3,0,7,6,12,11,0,5,9,8,2] [] Required := by
  refine advance 8 10 ?_ step415909
  decide +kernel

theorem step294677 : Forces 13 101 13 [1,3,0,7,6,12,11,0,5,9,8,2] [] Required := by
  refine advance 3 5 ?_ step372732
  decide +kernel

theorem step294678 : Forces 13 101 13 [1,3,0,7,6,0,11,12,5,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step203901 : Forces 13 101 12 [1,3,0,7,6,0,11,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step294675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294676⟩, True.intro⟩, True.intro⟩, step294677⟩, True.intro⟩, step294678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203902 : Forces 13 101 12 [1,3,0,7,6,0,0,11,5,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step129162 : Forces 13 101 11 [1,3,0,7,6,0,0,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step203898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203899⟩, True.intro⟩, True.intro⟩, step203900⟩, step203901⟩, step203902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71125 : Forces 13 101 10 [1,3,0,7,6,0,0,0,5,9,8,2] [] Required := by
  refine advance 10 12 ?_ step129162
  decide +kernel

theorem step33138 : Forces 13 101 9 [1,3,0,7,6,0,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step71120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71121⟩, True.intro⟩, True.intro⟩, step71122⟩, step71123⟩, step71124⟩, True.intro⟩, step71125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14653 : Forces 13 101 8 [1,3,0,7,6,0,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33133⟩, True.intro⟩, True.intro⟩, step33134⟩, step33135⟩, step33136⟩, True.intro⟩, step33137⟩, step33138⟩, True.intro⟩
  decide +kernel

theorem step33139 : Forces 13 101 9 [1,3,0,0,6,7,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step71126 : Forces 13 101 10 [1,3,8,0,6,7,0,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839478a41852082902),(1,p 0x659314926990730739468841842082102),(1,p 0xc98a5134473982908)] ?_
  decide +kernel

theorem step71127 : Forces 13 101 10 [1,3,8,9,6,7,0,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c8),(1,p 0x32c98a4934c839839ca),(1,p 0x64c5289a239cc)] ?_
  decide +kernel

theorem step71128 : Forces 13 101 10 [1,3,8,0,6,7,9,0,5,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a495290712830841478c41852082902),(834,p 0x32a94a4884202108),(1666,p 0x64a5284210)] ?_
  decide +kernel

theorem step71129 : Forces 13 101 10 [1,3,8,0,6,7,0,9,5,0,0,2] [] Required := by
  refine priced 40 [(3,p 0x32c98a48c520a92730939478c41862083102),(1,p 0xc94a50739c2108),(6,p 0x64a52839ce),(1,p 0x325294)] ?_
  decide +kernel

theorem step71130 : Forces 13 101 10 [1,3,8,0,6,7,0,0,5,9,0,2] [] Required := by
  refine priced 9998 [(588,p 0x3262d4316932a94730939478c41862083102),(588,p 0xc96b5113c73982108),(1765,p 0x62d644739c2108)] ?_
  decide +kernel

theorem step71131 : Forces 13 101 10 [1,3,8,0,6,7,0,0,5,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33140 : Forces 13 101 9 [1,3,8,0,6,7,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71127⟩, True.intro⟩, True.intro⟩, step71128⟩, step71129⟩, True.intro⟩, step71130⟩, step71131⟩, True.intro⟩
  decide +kernel

theorem step71132 : Forces 13 101 10 [1,3,0,8,6,7,0,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step71133 : Forces 13 101 10 [1,3,9,8,6,7,0,0,5,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step129163 : Forces 13 101 11 [1,3,0,8,6,7,9,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step129164 : Forces 13 101 11 [1,3,10,8,6,7,9,0,5,0,0,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step129165 : Forces 13 101 11 [1,3,0,8,6,7,9,10,5,0,0,2] [] Required := by
  refine priced 10002 [(247,p 0x32c98a48c520628e34618830c2),(123,p 0x1964c524629034618830c2),(247,p 0x1964c524629034518828c2),(618,p 0xcb262922c318818c2)] ?_
  decide +kernel

theorem step203903 : Forces 13 101 12 [1,3,0,8,6,7,9,0,5,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203904 : Forces 13 101 12 [1,3,11,8,6,7,9,0,5,10,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step203905 : Forces 13 101 12 [1,3,0,8,6,7,9,11,5,10,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step203906 : Forces 13 101 12 [1,3,0,8,6,7,9,0,5,10,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step129166 : Forces 13 101 11 [1,3,0,8,6,7,9,0,5,10,0,2] [] Required := by
  refine splitGap ?_ step203903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203905⟩, True.intro⟩, True.intro⟩, step203906⟩, True.intro⟩
  decide +kernel

theorem step203907 : Forces 13 101 12 [1,3,0,8,6,7,9,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step203908 : Forces 13 101 12 [1,3,11,8,6,7,9,0,5,0,10,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step203909 : Forces 13 101 12 [1,3,0,8,6,7,9,11,5,0,10,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step203910 : Forces 13 101 12 [1,3,0,8,6,7,9,0,5,11,10,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step129167 : Forces 13 101 11 [1,3,0,8,6,7,9,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step203907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203909⟩, True.intro⟩, step203910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71134 : Forces 13 101 10 [1,3,0,8,6,7,9,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129165⟩, True.intro⟩, step129166⟩, step129167⟩, True.intro⟩
  decide +kernel

theorem step71135 : Forces 13 101 10 [1,3,0,8,6,7,0,9,5,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step71136 : Forces 13 101 10 [1,3,0,8,6,7,0,0,5,9,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step129168 : Forces 13 101 11 [1,3,0,8,6,7,0,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step129169 : Forces 13 101 11 [1,3,10,8,6,7,0,0,5,0,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step294679 : Forces 13 101 13 [1,3,0,8,6,7,10,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294680 : Forces 13 101 13 [1,3,12,8,6,7,10,0,5,0,9,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step294681 : Forces 13 101 13 [1,3,0,8,6,7,10,12,5,0,9,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step294682 : Forces 13 101 13 [1,3,0,8,6,7,10,0,5,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step203911 : Forces 13 101 12 [1,3,0,8,6,7,10,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294681⟩, True.intro⟩, step294682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129170 : Forces 13 101 11 [1,3,0,8,6,7,10,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203911
  decide +kernel

theorem step129171 : Forces 13 101 11 [1,3,0,8,6,7,0,10,5,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step129172 : Forces 13 101 11 [1,3,0,8,6,7,0,0,5,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step71137 : Forces 13 101 10 [1,3,0,8,6,7,0,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129170⟩, step129171⟩, True.intro⟩, step129172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33141 : Forces 13 101 9 [1,3,0,8,6,7,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71134⟩, step71135⟩, True.intro⟩, step71136⟩, step71137⟩, True.intro⟩
  decide +kernel

theorem step71138 : Forces 13 101 10 [1,3,0,0,6,7,8,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step71139 : Forces 13 101 10 [1,3,9,0,6,7,8,0,5,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step71140 : Forces 13 101 10 [1,3,0,9,6,7,8,0,5,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step71141 : Forces 13 101 10 [1,3,0,0,6,7,8,9,5,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step129173 : Forces 13 101 11 [1,3,0,0,6,7,8,0,5,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step129174 : Forces 13 101 11 [1,3,10,0,6,7,8,0,5,9,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step203912 : Forces 13 101 12 [1,3,0,10,6,7,8,0,5,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203913 : Forces 13 101 12 [1,3,11,10,6,7,8,0,5,9,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step203914 : Forces 13 101 12 [1,3,0,10,6,7,8,11,5,9,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step203915 : Forces 13 101 12 [1,3,0,10,6,7,8,0,5,9,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step129175 : Forces 13 101 11 [1,3,0,10,6,7,8,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step203912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203914⟩, True.intro⟩, True.intro⟩, step203915⟩, True.intro⟩
  decide +kernel

theorem step129176 : Forces 13 101 11 [1,3,0,0,6,7,8,10,5,9,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step129177 : Forces 13 101 11 [1,3,0,0,6,7,8,0,5,9,10,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step71142 : Forces 13 101 10 [1,3,0,0,6,7,8,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step129173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129174⟩, step129175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129176⟩, True.intro⟩, True.intro⟩, step129177⟩, True.intro⟩
  decide +kernel

theorem step129178 : Forces 13 101 11 [1,3,0,0,6,7,8,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step129179 : Forces 13 101 11 [1,3,10,0,6,7,8,0,5,0,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step294683 : Forces 13 101 13 [1,3,0,10,6,7,8,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294684 : Forces 13 101 13 [1,3,12,10,6,7,8,0,5,0,9,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step294685 : Forces 13 101 13 [1,3,0,10,6,7,8,12,5,0,9,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step294686 : Forces 13 101 13 [1,3,0,10,6,7,8,0,5,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step203916 : Forces 13 101 12 [1,3,0,10,6,7,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294685⟩, True.intro⟩, step294686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129180 : Forces 13 101 11 [1,3,0,10,6,7,8,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203916
  decide +kernel

theorem step129181 : Forces 13 101 11 [1,3,0,0,6,7,8,10,5,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step129182 : Forces 13 101 11 [1,3,0,0,6,7,8,0,5,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step71143 : Forces 13 101 10 [1,3,0,0,6,7,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129179⟩, step129180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129181⟩, True.intro⟩, step129182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33142 : Forces 13 101 9 [1,3,0,0,6,7,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71139⟩, step71140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71141⟩, True.intro⟩, step71142⟩, step71143⟩, True.intro⟩
  decide +kernel

theorem step33143 : Forces 13 101 9 [1,3,0,0,6,7,0,8,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step33144 : Forces 13 101 9 [1,3,0,0,6,7,0,0,5,8,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step71144 : Forces 13 101 10 [1,3,0,0,6,7,0,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step71145 : Forces 13 101 10 [1,3,9,0,6,7,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step203917 : Forces 13 101 12 [1,3,0,9,6,7,0,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step203918 : Forces 13 101 12 [1,3,11,9,6,7,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step294687 : Forces 13 101 13 [1,3,0,9,6,7,11,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294688 : Forces 13 101 13 [1,3,12,9,6,7,11,0,5,0,8,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step294689 : Forces 13 101 13 [1,3,0,9,6,7,11,12,5,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step294690 : Forces 13 101 13 [1,3,0,9,6,7,11,0,5,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step203919 : Forces 13 101 12 [1,3,0,9,6,7,11,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294689⟩, True.intro⟩, step294690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294691 : Forces 13 101 13 [1,3,0,9,6,7,0,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294692 : Forces 13 101 13 [1,3,12,9,6,7,0,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step294693 : Forces 13 101 13 [1,3,0,9,6,7,12,11,5,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step294694 : Forces 13 101 13 [1,3,0,9,6,7,0,11,5,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step203920 : Forces 13 101 12 [1,3,0,9,6,7,0,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step294691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294693⟩, True.intro⟩, True.intro⟩, step294694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294695 : Forces 13 101 13 [1,3,0,9,6,7,0,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step294696 : Forces 13 101 13 [1,3,12,9,6,7,0,0,5,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step294697 : Forces 13 101 13 [1,3,0,9,6,7,12,0,5,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step415910 : Forces 13 101 15 [1,3,0,9,6,7,0,12,5,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step415911 : Forces 13 101 15 [1,3,14,9,6,7,0,12,5,11,8,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step415912 : Forces 13 101 15 [1,3,0,9,6,7,14,12,5,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step372733 : Forces 13 101 14 [1,3,0,9,6,7,0,12,5,11,8,2] [] Required := by
  refine splitGap ?_ step415910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294698 : Forces 13 101 13 [1,3,0,9,6,7,0,12,5,11,8,2] [] Required := by
  refine advance 4 6 ?_ step372733
  decide +kernel

theorem step203921 : Forces 13 101 12 [1,3,0,9,6,7,0,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step294695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294697⟩, step294698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129183 : Forces 13 101 11 [1,3,0,9,6,7,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step203917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203919⟩, step203920⟩, True.intro⟩, step203921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71146 : Forces 13 101 10 [1,3,0,9,6,7,0,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129183
  decide +kernel

theorem step203922 : Forces 13 101 12 [1,3,0,0,6,7,9,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step294699 : Forces 13 101 13 [1,3,11,0,6,7,9,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step294700 : Forces 13 101 13 [1,3,11,12,6,7,9,0,5,0,8,2] [] Required := by
  refine priced 10001 [(256,p 0xc98a49929071283094144208),(770,p 0x32629254941c420c),(2051,p 0xa5284210)] ?_
  decide +kernel

theorem step294701 : Forces 13 101 13 [1,3,11,0,6,7,9,12,5,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step294702 : Forces 13 101 13 [1,3,11,0,6,7,9,0,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step203923 : Forces 13 101 12 [1,3,11,0,6,7,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294701⟩, True.intro⟩, step294702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294703 : Forces 13 101 13 [1,3,0,11,6,7,9,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294704 : Forces 13 101 13 [1,3,12,11,6,7,9,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step294705 : Forces 13 101 13 [1,3,0,11,6,7,9,12,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step294706 : Forces 13 101 13 [1,3,0,11,6,7,9,0,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step203924 : Forces 13 101 12 [1,3,0,11,6,7,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294705⟩, True.intro⟩, step294706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203925 : Forces 13 101 12 [1,3,0,0,6,7,9,11,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step203926 : Forces 13 101 12 [1,3,0,0,6,7,9,0,5,11,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step129184 : Forces 13 101 11 [1,3,0,0,6,7,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step203922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203923⟩, step203924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203925⟩, True.intro⟩, step203926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71147 : Forces 13 101 10 [1,3,0,0,6,7,9,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129184
  decide +kernel

theorem step203927 : Forces 13 101 12 [1,3,0,0,6,7,0,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step203928 : Forces 13 101 12 [1,3,11,0,6,7,0,9,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step294707 : Forces 13 101 13 [1,3,0,11,6,7,0,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294708 : Forces 13 101 13 [1,3,12,11,6,7,0,9,5,0,8,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step294709 : Forces 13 101 13 [1,3,0,11,6,7,12,9,5,0,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step294710 : Forces 13 101 13 [1,3,0,11,6,7,0,9,5,12,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step203929 : Forces 13 101 12 [1,3,0,11,6,7,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294709⟩, True.intro⟩, True.intro⟩, step294710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294711 : Forces 13 101 13 [1,3,0,0,6,7,11,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step449689 : Forces 13 101 18 [1,3,12,0,6,7,11,9,5,0,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449690 : Forces 13 101 18 [1,3,12,17,6,7,11,9,5,0,8,2] [] Required := by
  refine collision 1 4 5 9 32 ?_
  decide +kernel

theorem step449691 : Forces 13 101 18 [1,3,12,0,6,7,11,9,5,17,8,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step446124 : Forces 13 101 17 [1,3,12,0,6,7,11,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step449689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437039 : Forces 13 101 16 [1,3,12,0,6,7,11,9,5,0,8,2] [] Required := by
  refine advance 0 3 ?_ step446124
  decide +kernel

theorem step415913 : Forces 13 101 15 [1,3,12,0,6,7,11,9,5,0,8,2] [] Required := by
  refine advance 1 3 ?_ step437039
  decide +kernel

theorem step372734 : Forces 13 101 14 [1,3,12,0,6,7,11,9,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step415913
  decide +kernel

theorem step294712 : Forces 13 101 13 [1,3,12,0,6,7,11,9,5,0,8,2] [] Required := by
  refine advance 4 6 ?_ step372734
  decide +kernel

theorem step294713 : Forces 13 101 13 [1,3,0,12,6,7,11,9,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step294714 : Forces 13 101 13 [1,3,0,0,6,7,11,9,5,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step203930 : Forces 13 101 12 [1,3,0,0,6,7,11,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294712⟩, step294713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294715 : Forces 13 101 13 [1,3,0,0,6,7,0,9,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step294716 : Forces 13 101 13 [1,3,12,0,6,7,0,9,5,11,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step294717 : Forces 13 101 13 [1,3,0,12,6,7,0,9,5,11,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step294718 : Forces 13 101 13 [1,3,0,0,6,7,12,9,5,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step203931 : Forces 13 101 12 [1,3,0,0,6,7,0,9,5,11,8,2] [] Required := by
  refine splitGap ?_ step294715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294716⟩, step294717⟩, True.intro⟩, True.intro⟩, step294718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129185 : Forces 13 101 11 [1,3,0,0,6,7,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step203927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203928⟩, step203929⟩, True.intro⟩, True.intro⟩, step203930⟩, True.intro⟩, True.intro⟩, step203931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71148 : Forces 13 101 10 [1,3,0,0,6,7,0,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129185
  decide +kernel

theorem step71149 : Forces 13 101 10 [1,3,0,0,6,7,0,0,5,9,8,2] [] Required := by
  refine priced 10000 [(769,p 0x5511ce60e728d24318818c2),(769,p 0x5511ce60e728d1c318818c2),(770,p 0x54f1ce60e728d1c318818c2),(769,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step33145 : Forces 13 101 9 [1,3,0,0,6,7,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step71144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71145⟩, step71146⟩, True.intro⟩, True.intro⟩, step71147⟩, step71148⟩, True.intro⟩, step71149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14654 : Forces 13 101 8 [1,3,0,0,6,7,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33140⟩, step33141⟩, True.intro⟩, True.intro⟩, step33142⟩, step33143⟩, True.intro⟩, step33144⟩, step33145⟩, True.intro⟩
  decide +kernel

end Pure13L101
