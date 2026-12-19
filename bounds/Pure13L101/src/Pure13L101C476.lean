import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28690 : Forces 13 101 9 [1,4,0,0,0,0,7,0,2,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step113954 : Forces 13 101 11 [1,4,8,0,0,0,7,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step113955 : Forces 13 101 11 [1,4,8,10,0,0,7,0,2,0,6,3] [] Required := by
  refine priced 9998 [(1111,p 0x1931492a4a0e4cf18a40a51852882942),(370,p 0x3262924c941c79a2948),(741,p 0x8420318c)] ?_
  decide +kernel

theorem step181858 : Forces 13 101 12 [1,4,8,0,10,0,7,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181859 : Forces 13 101 12 [1,4,8,11,10,0,7,0,2,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step408809 : Forces 13 101 15 [1,4,8,0,10,11,7,0,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434162 : Forces 13 101 16 [1,4,8,14,10,11,7,0,2,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434163 : Forces 13 101 16 [1,4,8,14,10,11,7,15,2,0,6,3] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step434164 : Forces 13 101 16 [1,4,8,14,10,11,7,0,2,15,6,3] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step408810 : Forces 13 101 15 [1,4,8,14,10,11,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step434162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434163⟩, True.intro⟩, step434164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408811 : Forces 13 101 15 [1,4,8,0,10,11,7,14,2,0,6,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step408812 : Forces 13 101 15 [1,4,8,0,10,11,7,0,2,14,6,3] [] Required := by
  refine priced 5 [(1,p 0x54941c58841842082102)] ?_
  decide +kernel

theorem step358674 : Forces 13 101 14 [1,4,8,0,10,11,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step408809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408811⟩, True.intro⟩, step408812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269662 : Forces 13 101 13 [1,4,8,0,10,11,7,0,2,0,6,3] [] Required := by
  refine advance 0 3 ?_ step358674
  decide +kernel

theorem step181860 : Forces 13 101 12 [1,4,8,0,10,11,7,0,2,0,6,3] [] Required := by
  refine advance 1 3 ?_ step269662
  decide +kernel

theorem step181861 : Forces 13 101 12 [1,4,8,0,10,0,7,11,2,0,6,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181862 : Forces 13 101 12 [1,4,8,0,10,0,7,0,2,11,6,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step113956 : Forces 13 101 11 [1,4,8,0,10,0,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181859⟩, True.intro⟩, step181860⟩, True.intro⟩, step181861⟩, True.intro⟩, step181862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181863 : Forces 13 101 12 [1,4,8,0,0,10,7,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step408813 : Forces 13 101 15 [1,4,8,11,0,10,7,0,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step408814 : Forces 13 101 15 [1,4,8,11,14,10,7,0,2,0,6,3] [] Required := by
  refine collision 0 4 4 6 24 ?_
  decide +kernel

theorem step408815 : Forces 13 101 15 [1,4,8,11,0,10,7,14,2,0,6,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step408816 : Forces 13 101 15 [1,4,8,11,0,10,7,0,2,14,6,3] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step358675 : Forces 13 101 14 [1,4,8,11,0,10,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step408813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408814⟩, True.intro⟩, True.intro⟩, step408815⟩, True.intro⟩, step408816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269663 : Forces 13 101 13 [1,4,8,11,0,10,7,0,2,0,6,3] [] Required := by
  refine advance 0 3 ?_ step358675
  decide +kernel

theorem step181864 : Forces 13 101 12 [1,4,8,11,0,10,7,0,2,0,6,3] [] Required := by
  refine advance 1 3 ?_ step269663
  decide +kernel

theorem step408817 : Forces 13 101 15 [1,4,8,0,11,10,7,0,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434165 : Forces 13 101 16 [1,4,8,14,11,10,7,0,2,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434166 : Forces 13 101 16 [1,4,8,14,11,10,7,15,2,0,6,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step434167 : Forces 13 101 16 [1,4,8,14,11,10,7,0,2,15,6,3] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step408818 : Forces 13 101 15 [1,4,8,14,11,10,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step434165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434166⟩, True.intro⟩, step434167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408819 : Forces 13 101 15 [1,4,8,0,11,10,7,14,2,0,6,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step408820 : Forces 13 101 15 [1,4,8,0,11,10,7,0,2,14,6,3] [] Required := by
  refine priced 5 [(1,p 0x54941c58841842082102)] ?_
  decide +kernel

theorem step358676 : Forces 13 101 14 [1,4,8,0,11,10,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step408817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408819⟩, True.intro⟩, step408820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269664 : Forces 13 101 13 [1,4,8,0,11,10,7,0,2,0,6,3] [] Required := by
  refine advance 0 3 ?_ step358676
  decide +kernel

theorem step181865 : Forces 13 101 12 [1,4,8,0,11,10,7,0,2,0,6,3] [] Required := by
  refine advance 1 3 ?_ step269664
  decide +kernel

theorem step181866 : Forces 13 101 12 [1,4,8,0,0,10,7,11,2,0,6,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181867 : Forces 13 101 12 [1,4,8,0,0,10,7,0,2,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step113957 : Forces 13 101 11 [1,4,8,0,0,10,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181864⟩, step181865⟩, True.intro⟩, True.intro⟩, step181866⟩, True.intro⟩, step181867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113958 : Forces 13 101 11 [1,4,8,0,0,0,7,10,2,0,6,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step113959 : Forces 13 101 11 [1,4,8,0,0,0,7,0,2,10,6,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step61230 : Forces 13 101 10 [1,4,8,0,0,0,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113955⟩, step113956⟩, step113957⟩, True.intro⟩, step113958⟩, True.intro⟩, step113959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28691 : Forces 13 101 9 [1,4,8,0,0,0,7,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61230
  decide +kernel

theorem step113960 : Forces 13 101 11 [1,4,0,8,0,0,7,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step113961 : Forces 13 101 11 [1,4,10,8,0,0,7,0,2,0,6,3] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4cf18a40a51852882942),(715,p 0x64c524a9283933c62902946)] ?_
  decide +kernel

theorem step181868 : Forces 13 101 12 [1,4,0,8,10,0,7,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181869 : Forces 13 101 12 [1,4,11,8,10,0,7,0,2,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step181870 : Forces 13 101 12 [1,4,0,8,10,11,7,0,2,0,6,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step181871 : Forces 13 101 12 [1,4,0,8,10,0,7,11,2,0,6,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step181872 : Forces 13 101 12 [1,4,0,8,10,0,7,0,2,11,6,3] [] Required := by
  refine priced 25 [(1,p 0x32520e4c731439882c418820c2),(3,p 0x2a4a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step113962 : Forces 13 101 11 [1,4,0,8,10,0,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181869⟩, True.intro⟩, True.intro⟩, step181870⟩, True.intro⟩, step181871⟩, True.intro⟩, step181872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181873 : Forces 13 101 12 [1,4,0,8,0,10,7,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step269665 : Forces 13 101 13 [1,4,11,8,0,10,7,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step269666 : Forces 13 101 13 [1,4,11,8,12,10,7,0,2,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step269667 : Forces 13 101 13 [1,4,11,8,0,10,7,12,2,0,6,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step269668 : Forces 13 101 13 [1,4,11,8,0,10,7,0,2,12,6,3] [] Required := by
  refine collision 1 4 8 12 23 ?_
  decide +kernel

theorem step181874 : Forces 13 101 12 [1,4,11,8,0,10,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269666⟩, True.intro⟩, True.intro⟩, step269667⟩, True.intro⟩, step269668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269669 : Forces 13 101 13 [1,4,0,8,11,10,7,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269670 : Forces 13 101 13 [1,4,12,8,11,10,7,0,2,0,6,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step269671 : Forces 13 101 13 [1,4,0,8,11,10,7,12,2,0,6,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step269672 : Forces 13 101 13 [1,4,0,8,11,10,7,0,2,12,6,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step181875 : Forces 13 101 12 [1,4,0,8,11,10,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269671⟩, True.intro⟩, step269672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269673 : Forces 13 101 13 [1,4,0,8,0,10,7,11,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step269674 : Forces 13 101 13 [1,4,12,8,0,10,7,11,2,0,6,3] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step269675 : Forces 13 101 13 [1,4,0,8,12,10,7,11,2,0,6,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step269676 : Forces 13 101 13 [1,4,0,8,0,10,7,11,2,12,6,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step181876 : Forces 13 101 12 [1,4,0,8,0,10,7,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step269673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269674⟩, True.intro⟩, step269675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181877 : Forces 13 101 12 [1,4,0,8,0,10,7,0,2,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step113963 : Forces 13 101 11 [1,4,0,8,0,10,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181874⟩, True.intro⟩, step181875⟩, True.intro⟩, True.intro⟩, step181876⟩, True.intro⟩, step181877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181878 : Forces 13 101 12 [1,4,0,8,0,0,7,10,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step181879 : Forces 13 101 12 [1,4,11,8,0,0,7,10,2,0,6,3] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step181880 : Forces 13 101 12 [1,4,0,8,11,0,7,10,2,0,6,3] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step358677 : Forces 13 101 14 [1,4,0,8,0,11,7,10,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step358678 : Forces 13 101 14 [1,4,13,8,0,11,7,10,2,0,6,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step408821 : Forces 13 101 15 [1,4,0,8,13,11,7,10,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408822 : Forces 13 101 15 [1,4,14,8,13,11,7,10,2,0,6,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step408823 : Forces 13 101 15 [1,4,0,8,13,11,7,10,2,14,6,3] [] Required := by
  refine collision 3 6 7 11 32 ?_
  decide +kernel

theorem step358679 : Forces 13 101 14 [1,4,0,8,13,11,7,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step408821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358680 : Forces 13 101 14 [1,4,0,8,0,11,7,10,2,13,6,3] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step269677 : Forces 13 101 13 [1,4,0,8,0,11,7,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step358677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358678⟩, True.intro⟩, step358679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181881 : Forces 13 101 12 [1,4,0,8,0,11,7,10,2,0,6,3] [] Required := by
  refine advance 7 9 ?_ step269677
  decide +kernel

theorem step181882 : Forces 13 101 12 [1,4,0,8,0,0,7,10,2,11,6,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step113964 : Forces 13 101 11 [1,4,0,8,0,0,7,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step181878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181879⟩, True.intro⟩, step181880⟩, step181881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113965 : Forces 13 101 11 [1,4,0,8,0,0,7,0,2,10,6,3] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step61231 : Forces 13 101 10 [1,4,0,8,0,0,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113961⟩, True.intro⟩, step113962⟩, step113963⟩, True.intro⟩, step113964⟩, True.intro⟩, step113965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28692 : Forces 13 101 9 [1,4,0,8,0,0,7,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61231
  decide +kernel

theorem step113966 : Forces 13 101 11 [1,4,0,0,8,0,7,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step181883 : Forces 13 101 12 [1,4,10,0,8,0,7,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181884 : Forces 13 101 12 [1,4,10,11,8,0,7,0,2,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269678 : Forces 13 101 13 [1,4,10,0,8,11,7,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269679 : Forces 13 101 13 [1,4,10,12,8,11,7,0,2,0,6,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step269680 : Forces 13 101 13 [1,4,10,0,8,11,7,12,2,0,6,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269681 : Forces 13 101 13 [1,4,10,0,8,11,7,0,2,12,6,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step181885 : Forces 13 101 12 [1,4,10,0,8,11,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269680⟩, True.intro⟩, step269681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269682 : Forces 13 101 13 [1,4,10,0,8,0,7,11,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step269683 : Forces 13 101 13 [1,4,10,12,8,0,7,11,2,0,6,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step269684 : Forces 13 101 13 [1,4,10,0,8,12,7,11,2,0,6,3] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step269685 : Forces 13 101 13 [1,4,10,0,8,0,7,11,2,12,6,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step181886 : Forces 13 101 12 [1,4,10,0,8,0,7,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step269682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269683⟩, True.intro⟩, step269684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181887 : Forces 13 101 12 [1,4,10,0,8,0,7,0,2,11,6,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step113967 : Forces 13 101 11 [1,4,10,0,8,0,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181884⟩, True.intro⟩, step181885⟩, True.intro⟩, step181886⟩, True.intro⟩, step181887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181888 : Forces 13 101 12 [1,4,0,10,8,0,7,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181889 : Forces 13 101 12 [1,4,11,10,8,0,7,0,2,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step181890 : Forces 13 101 12 [1,4,0,10,8,11,7,0,2,0,6,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step181891 : Forces 13 101 12 [1,4,0,10,8,0,7,11,2,0,6,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step181892 : Forces 13 101 12 [1,4,0,10,8,0,7,0,2,11,6,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a24318818c2)] ?_
  decide +kernel

theorem step113968 : Forces 13 101 11 [1,4,0,10,8,0,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181889⟩, True.intro⟩, True.intro⟩, step181890⟩, True.intro⟩, step181891⟩, True.intro⟩, step181892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181893 : Forces 13 101 12 [1,4,0,0,8,10,7,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269686 : Forces 13 101 13 [1,4,11,0,8,10,7,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step358681 : Forces 13 101 14 [1,4,11,12,8,10,7,0,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358682 : Forces 13 101 14 [1,4,11,12,8,10,7,13,2,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step358683 : Forces 13 101 14 [1,4,11,12,8,10,7,0,2,13,6,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step269687 : Forces 13 101 13 [1,4,11,12,8,10,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step358681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358682⟩, True.intro⟩, step358683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358684 : Forces 13 101 14 [1,4,11,0,8,10,7,12,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step358685 : Forces 13 101 14 [1,4,11,13,8,10,7,12,2,0,6,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step358686 : Forces 13 101 14 [1,4,11,0,8,10,7,12,2,13,6,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step269688 : Forces 13 101 13 [1,4,11,0,8,10,7,12,2,0,6,3] [] Required := by
  refine splitGap ?_ step358684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269689 : Forces 13 101 13 [1,4,11,0,8,10,7,0,2,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step181894 : Forces 13 101 12 [1,4,11,0,8,10,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269688⟩, True.intro⟩, step269689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269690 : Forces 13 101 13 [1,4,0,11,8,10,7,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269691 : Forces 13 101 13 [1,4,12,11,8,10,7,0,2,0,6,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step269692 : Forces 13 101 13 [1,4,0,11,8,10,7,12,2,0,6,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step269693 : Forces 13 101 13 [1,4,0,11,8,10,7,0,2,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step181895 : Forces 13 101 12 [1,4,0,11,8,10,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269692⟩, True.intro⟩, step269693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181896 : Forces 13 101 12 [1,4,0,0,8,10,7,11,2,0,6,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step181897 : Forces 13 101 12 [1,4,0,0,8,10,7,0,2,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step113969 : Forces 13 101 11 [1,4,0,0,8,10,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181894⟩, step181895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181896⟩, True.intro⟩, step181897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113970 : Forces 13 101 11 [1,4,0,0,8,0,7,10,2,0,6,3] [] Required := by
  refine priced 21 [(1,p 0x19314918a40b51c992628f34518828c2),(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step113971 : Forces 13 101 11 [1,4,0,0,8,0,7,0,2,10,6,3] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step61232 : Forces 13 101 10 [1,4,0,0,8,0,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113967⟩, step113968⟩, True.intro⟩, step113969⟩, True.intro⟩, step113970⟩, True.intro⟩, step113971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28693 : Forces 13 101 9 [1,4,0,0,8,0,7,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61232
  decide +kernel

theorem step113972 : Forces 13 101 11 [1,4,0,0,0,8,7,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step113973 : Forces 13 101 11 [1,4,10,0,0,8,7,0,2,0,6,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step181898 : Forces 13 101 12 [1,4,0,10,0,8,7,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step181899 : Forces 13 101 12 [1,4,11,10,0,8,7,0,2,0,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step269694 : Forces 13 101 13 [1,4,0,10,11,8,7,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269695 : Forces 13 101 13 [1,4,12,10,11,8,7,0,2,0,6,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step269696 : Forces 13 101 13 [1,4,0,10,11,8,7,12,2,0,6,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step269697 : Forces 13 101 13 [1,4,0,10,11,8,7,0,2,12,6,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step181900 : Forces 13 101 12 [1,4,0,10,11,8,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269696⟩, True.intro⟩, step269697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269698 : Forces 13 101 13 [1,4,0,10,0,8,7,11,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step269699 : Forces 13 101 13 [1,4,12,10,0,8,7,11,2,0,6,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step269700 : Forces 13 101 13 [1,4,0,10,12,8,7,11,2,0,6,3] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step269701 : Forces 13 101 13 [1,4,0,10,0,8,7,11,2,12,6,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step181901 : Forces 13 101 12 [1,4,0,10,0,8,7,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step269698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269699⟩, True.intro⟩, step269700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181902 : Forces 13 101 12 [1,4,0,10,0,8,7,0,2,11,6,3] [] Required := by
  refine priced 25 [(1,p 0x32520e25061e39482c418820c2),(3,p 0x1525071e314824418820c2)] ?_
  decide +kernel

theorem step113974 : Forces 13 101 11 [1,4,0,10,0,8,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181899⟩, True.intro⟩, step181900⟩, True.intro⟩, True.intro⟩, step181901⟩, True.intro⟩, step181902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181903 : Forces 13 101 12 [1,4,0,0,10,8,7,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181904 : Forces 13 101 12 [1,4,11,0,10,8,7,0,2,0,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step269702 : Forces 13 101 13 [1,4,0,11,10,8,7,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step358687 : Forces 13 101 14 [1,4,12,11,10,8,7,0,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358688 : Forces 13 101 14 [1,4,12,11,10,8,7,13,2,0,6,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step358689 : Forces 13 101 14 [1,4,12,11,10,8,7,0,2,13,6,3] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step269703 : Forces 13 101 13 [1,4,12,11,10,8,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step358687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358688⟩, True.intro⟩, step358689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269704 : Forces 13 101 13 [1,4,0,11,10,8,7,12,2,0,6,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step269705 : Forces 13 101 13 [1,4,0,11,10,8,7,0,2,12,6,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step181905 : Forces 13 101 12 [1,4,0,11,10,8,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269704⟩, True.intro⟩, step269705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181906 : Forces 13 101 12 [1,4,0,0,10,8,7,11,2,0,6,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step181907 : Forces 13 101 12 [1,4,0,0,10,8,7,0,2,11,6,3] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step113975 : Forces 13 101 11 [1,4,0,0,10,8,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181904⟩, step181905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181906⟩, True.intro⟩, step181907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181908 : Forces 13 101 12 [1,4,0,0,0,8,7,10,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step181909 : Forces 13 101 12 [1,4,11,0,0,8,7,10,2,0,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step181910 : Forces 13 101 12 [1,4,0,11,0,8,7,10,2,0,6,3] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] ?_
  decide +kernel

theorem step181911 : Forces 13 101 12 [1,4,0,0,11,8,7,10,2,0,6,3] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step181912 : Forces 13 101 12 [1,4,0,0,0,8,7,10,2,11,6,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step113976 : Forces 13 101 11 [1,4,0,0,0,8,7,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step181908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181909⟩, step181910⟩, step181911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113977 : Forces 13 101 11 [1,4,0,0,0,8,7,0,2,10,6,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step61233 : Forces 13 101 10 [1,4,0,0,0,8,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113973⟩, step113974⟩, step113975⟩, True.intro⟩, True.intro⟩, step113976⟩, True.intro⟩, step113977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28694 : Forces 13 101 9 [1,4,0,0,0,8,7,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61233
  decide +kernel

theorem step28695 : Forces 13 101 9 [1,4,0,0,0,0,7,8,2,0,6,3] [] Required := by
  refine priced 9999 [(833,p 0x326292314816a3934cf2c518828c2),(417,p 0xa94a48f2c91c318818c2),(417,p 0xf2c91c318818c2)] ?_
  decide +kernel

theorem step28696 : Forces 13 101 9 [1,4,0,0,0,0,7,0,2,8,6,3] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step13110 : Forces 13 101 8 [1,4,0,0,0,0,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step28690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28691⟩, step28692⟩, step28693⟩, step28694⟩, True.intro⟩, step28695⟩, True.intro⟩, step28696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13111 : Forces 13 101 8 [1,4,0,0,0,0,0,7,2,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step13112 : Forces 13 101 8 [1,4,0,0,0,0,0,0,2,7,6,3] [] Required := by
  refine collision 8 10 10 12 9 ?_
  decide +kernel

theorem step2357 : Forces 13 101 6 [1,0,4,0,0,0,0,0,2,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f1483162882),(1,p 0x32c98a4934d13cd1083122082),(1,p 0x3262944d13cd14840e1882)] ?_
  decide +kernel

theorem step2358 : Forces 13 101 6 [1,5,4,0,0,0,0,0,2,0,0,3] [] Required := by
  refine priced 9998 [(40,p 0x1964c524caa9a678c41852082902),(464,p 0x1964c524aa699e68c41852082902),(645,p 0x1964c524aa699e58a41842082102),(141,p 0x1964c524aa679e58a41842082102),(202,p 0x1954a52499e69a2108),(121,p 0x65529492679a314a),(202,p 0x19294a2679a294a),(564,p 0xc5ac79a294a)] ?_
  decide +kernel

theorem step2359 : Forces 13 101 6 [1,0,4,5,0,0,0,0,2,0,0,3] [] Required := by
  refine priced 5001 [(9,p 0x1964c524ca699e394818a3162882),(262,p 0x1964c524aa699e394818a3162882),(9,p 0x1964c524aa699a314818a3162882),(27,p 0x1964c524aa699a314814a3162882),(379,p 0x1964c524aa699a314814a3122082),(18,p 0x1964c5249a6796294814a3122082),(9,p 0x1964c5249a6696294814a3122082),(18,p 0x64a5289a6696294814a3122082)] ?_
  decide +kernel

theorem step6109 : Forces 13 101 7 [1,0,4,0,5,0,0,0,2,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f1483162882),(1,p 0x1964c5249a688e628d1083122082),(1,p 0x19314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step6110 : Forces 13 101 7 [1,6,4,0,5,0,0,0,2,0,0,3] [] Required := by
  refine priced 9998 [(339,p 0xcb262926554c931468c41852082902),(508,p 0xcb262925534c731468a41852082902),(339,p 0xcb262925533c731458a41842082102),(255,p 0x65529492679e318a),(84,p 0x65529492679a318a),(763,p 0x316b1e318c)] ?_
  decide +kernel

theorem step6111 : Forces 13 101 7 [1,0,4,6,5,0,0,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149329a6418a1cc4162882),(1,p 0x6593149269a2398a18c4122082),(1,p 0xc98a51344f18c50e1882)] ?_
  decide +kernel

theorem step6112 : Forces 13 101 7 [1,0,4,0,5,6,0,0,2,0,0,3] [] Required := by
  refine priced 9999 [(642,p 0xcb2629265524e612728f1c831a3082),(336,p 0xcb262924d31ce60e728b10830e1882),(28,p 0x195ca52499e39cc1ce50e1882),(419,p 0x32b94a4931ce70e1882),(28,p 0x32a94a4931ce70e1882),(83,p 0xcaa52921ce70e1882)] ?_
  decide +kernel

theorem step6113 : Forces 13 101 7 [1,0,4,0,5,0,6,0,2,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2629264a41c992628f1c83162882),(1,p 0xcb262924c941c78e628b14830e1882),(2,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step6114 : Forces 13 101 7 [1,0,4,0,5,0,0,6,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0xcb2629231482a992628d1883162882)] ?_
  decide +kernel

theorem step6115 : Forces 13 101 7 [1,0,4,0,5,0,0,0,2,6,0,3] [] Required := by
  refine priced 9999 [(68,p 0xc98b50c5a4cb2a94628f1c831a3082),(685,p 0xc98b50c5a4baa98e628d1483162882),(411,p 0xc98b50c5a49a688e628d1083122082),(35,p 0xc98b50c5a499e78e628b10830e1882),(274,p 0x3262d431692679e398a10840e1882),(34,p 0xc98b50c5a499e318c10840e1882)] ?_
  decide +kernel

theorem step13113 : Forces 13 101 8 [1,0,4,0,5,0,0,0,2,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step113978 : Forces 13 101 11 [1,7,4,0,5,0,0,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step113979 : Forces 13 101 11 [1,7,4,10,5,0,0,0,2,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step113980 : Forces 13 101 11 [1,7,4,0,5,10,0,0,2,0,6,3] [] Required := by
  refine priced 10000 [(909,p 0x1931492a990730739468a41852082902),(1818,p 0x2a52924c739c2108),(909,p 0x2239ce),(1819,p 0x39ce)] ?_
  decide +kernel

theorem step113981 : Forces 13 101 11 [1,7,4,0,5,0,10,0,2,0,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step113982 : Forces 13 101 11 [1,7,4,0,5,0,0,10,2,0,6,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step113983 : Forces 13 101 11 [1,7,4,0,5,0,0,0,2,10,6,3] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step61234 : Forces 13 101 10 [1,7,4,0,5,0,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113979⟩, True.intro⟩, step113980⟩, step113981⟩, step113982⟩, True.intro⟩, step113983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28697 : Forces 13 101 9 [1,7,4,0,5,0,0,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61234
  decide +kernel

theorem step13114 : Forces 13 101 8 [1,7,4,0,5,0,0,0,2,0,6,3] [] Required := by
  refine advance 0 2 ?_ step28697
  decide +kernel

theorem step13115 : Forces 13 101 8 [1,0,4,7,5,0,0,0,2,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step28698 : Forces 13 101 9 [1,0,4,0,5,7,0,0,2,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step28699 : Forces 13 101 9 [1,8,4,0,5,7,0,0,2,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step28700 : Forces 13 101 9 [1,0,4,8,5,7,0,0,2,0,6,3] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step28701 : Forces 13 101 9 [1,0,4,0,5,7,8,0,2,0,6,3] [] Required := by
  refine priced 10004 [(556,p 0x193149325a0e290612828f1c831a3082),(69,p 0x64c524992838f1883162882),(486,p 0x64c524992838b10830e1882),(972,p 0xa1082)] ?_
  decide +kernel

theorem step28702 : Forces 13 101 9 [1,0,4,0,5,7,0,8,2,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e612728d1883122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step28703 : Forces 13 101 9 [1,0,4,0,5,7,0,0,2,8,6,3] [] Required := by
  refine priced 10000 [(48,p 0x65728e612729120831a3082),(104,p 0x65728e612728f1c831a3082),(48,p 0x65728e610728f1c831a3082),(19,p 0x65720e610728f1c83162882),(200,p 0x65720e610728d1883162882),(200,p 0x65520e610728d1883162882),(19,p 0x5d520e610728d1883162882),(19,p 0x5d120e60e728d1483162882),(57,p 0x5d120e60e728b1483122082),(38,p 0x55120e60e728b1483122082),(19,p 0x2a890730b1483122082),(915,p 0x2288e730910830e1882)] ?_
  decide +kernel

theorem step13116 : Forces 13 101 8 [1,0,4,0,5,7,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step28698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28699⟩, True.intro⟩, step28700⟩, True.intro⟩, True.intro⟩, step28701⟩, step28702⟩, True.intro⟩, step28703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28704 : Forces 13 101 9 [1,0,4,0,5,0,7,0,2,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step28705 : Forces 13 101 9 [1,8,4,0,5,0,7,0,2,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step28706 : Forces 13 101 9 [1,0,4,8,5,0,7,0,2,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step28707 : Forces 13 101 9 [1,0,4,0,5,8,7,0,2,0,6,3] [] Required := by
  refine priced 10004 [(556,p 0x193149325a0e290612828f1c831a3082),(69,p 0x64c524992838f1883162882),(486,p 0x64c524992838b10830e1882),(972,p 0xa1082)] ?_
  decide +kernel

theorem step28708 : Forces 13 101 9 [1,0,4,0,5,0,7,8,2,0,6,3] [] Required := by
  refine priced 10001 [(625,p 0x19314918a40a51c992628f1883162882),(417,p 0x64c52478e628b1483122082),(208,p 0x64c52478e628b10830e1882),(625,p 0x18c60a1082)] ?_
  decide +kernel

theorem step28709 : Forces 13 101 9 [1,0,4,0,5,0,7,0,2,8,6,3] [] Required := by
  refine priced 10001 [(625,p 0x64a41c992628f1883162882),(417,p 0x4c941c78e628b1483122082),(208,p 0x4c941c78e628b10830e1882),(625,p 0x18c60a1082)] ?_
  decide +kernel

theorem step13117 : Forces 13 101 8 [1,0,4,0,5,0,7,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step28704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28705⟩, True.intro⟩, step28706⟩, True.intro⟩, step28707⟩, True.intro⟩, step28708⟩, True.intro⟩, step28709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13118 : Forces 13 101 8 [1,0,4,0,5,0,0,7,2,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step13119 : Forces 13 101 8 [1,0,4,0,5,0,0,0,2,7,6,3] [] Required := by
  refine collision 8 10 10 12 9 ?_
  decide +kernel

theorem step6116 : Forces 13 101 7 [1,0,4,0,5,0,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step13113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13114⟩, True.intro⟩, step13115⟩, True.intro⟩, step13116⟩, step13117⟩, step13118⟩, True.intro⟩, step13119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2360 : Forces 13 101 6 [1,0,4,0,5,0,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step6109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6110⟩, True.intro⟩, step6111⟩, True.intro⟩, step6112⟩, step6113⟩, step6114⟩, True.intro⟩, step6115⟩, step6116⟩, True.intro⟩
  decide +kernel

end Pure13L101
