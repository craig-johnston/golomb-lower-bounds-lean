import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62726 : Forces 13 101 10 [1,3,0,0,0,0,7,0,5,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step62727 : Forces 13 101 10 [1,3,9,0,0,0,7,0,5,0,2,6] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58841842082102),(1666,p 0x84206962108)] ?_
  decide +kernel

theorem step115834 : Forces 13 101 11 [1,3,0,9,0,0,7,0,5,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step115835 : Forces 13 101 11 [1,3,10,9,0,0,7,0,5,0,2,6] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4cf18a40a51852882942),(715,p 0x64c524a9283933c62902946)] ?_
  decide +kernel

theorem step184088 : Forces 13 101 12 [1,3,0,9,10,0,7,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184089 : Forces 13 101 12 [1,3,11,9,10,0,7,0,5,0,2,6] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step271751 : Forces 13 101 13 [1,3,0,9,10,11,7,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271752 : Forces 13 101 13 [1,3,12,9,10,11,7,0,5,0,2,6] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step271753 : Forces 13 101 13 [1,3,0,9,10,11,7,12,5,0,2,6] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step271754 : Forces 13 101 13 [1,3,0,9,10,11,7,0,5,12,2,6] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step184090 : Forces 13 101 12 [1,3,0,9,10,11,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271753⟩, True.intro⟩, step271754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184091 : Forces 13 101 12 [1,3,0,9,10,0,7,11,5,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step184092 : Forces 13 101 12 [1,3,0,9,10,0,7,0,5,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115836 : Forces 13 101 11 [1,3,0,9,10,0,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184089⟩, True.intro⟩, True.intro⟩, step184090⟩, True.intro⟩, step184091⟩, True.intro⟩, step184092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184093 : Forces 13 101 12 [1,3,0,9,0,10,7,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step184094 : Forces 13 101 12 [1,3,11,9,0,10,7,0,5,0,2,6] [] Required := by
  refine priced 10003 [(556,p 0xc98a493250712830f18a40a51852882942),(1111,p 0x193149264a0e21061e3148)] ?_
  decide +kernel

theorem step271755 : Forces 13 101 13 [1,3,0,9,11,10,7,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271756 : Forces 13 101 13 [1,3,12,9,11,10,7,0,5,0,2,6] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step271757 : Forces 13 101 13 [1,3,0,9,11,10,7,12,5,0,2,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step271758 : Forces 13 101 13 [1,3,0,9,11,10,7,0,5,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step184095 : Forces 13 101 12 [1,3,0,9,11,10,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271757⟩, True.intro⟩, step271758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271759 : Forces 13 101 13 [1,3,0,9,0,10,7,11,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271760 : Forces 13 101 13 [1,3,12,9,0,10,7,11,5,0,2,6] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step359553 : Forces 13 101 14 [1,3,0,9,12,10,7,11,5,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359554 : Forces 13 101 14 [1,3,13,9,12,10,7,11,5,0,2,6] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step359555 : Forces 13 101 14 [1,3,0,9,12,10,7,11,5,13,2,6] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step271761 : Forces 13 101 13 [1,3,0,9,12,10,7,11,5,0,2,6] [] Required := by
  refine splitGap ?_ step359553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271762 : Forces 13 101 13 [1,3,0,9,0,10,7,11,5,12,2,6] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step184096 : Forces 13 101 12 [1,3,0,9,0,10,7,11,5,0,2,6] [] Required := by
  refine splitGap ?_ step271759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271760⟩, True.intro⟩, step271761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184097 : Forces 13 101 12 [1,3,0,9,0,10,7,0,5,11,2,6] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step115837 : Forces 13 101 11 [1,3,0,9,0,10,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184094⟩, True.intro⟩, step184095⟩, True.intro⟩, True.intro⟩, step184096⟩, True.intro⟩, step184097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184098 : Forces 13 101 12 [1,3,0,9,0,0,7,10,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step184099 : Forces 13 101 12 [1,3,11,9,0,0,7,10,5,0,2,6] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step184100 : Forces 13 101 12 [1,3,0,9,11,0,7,10,5,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step271763 : Forces 13 101 13 [1,3,0,9,0,11,7,10,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271764 : Forces 13 101 13 [1,3,12,9,0,11,7,10,5,0,2,6] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step271765 : Forces 13 101 13 [1,3,0,9,12,11,7,10,5,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step271766 : Forces 13 101 13 [1,3,0,9,0,11,7,10,5,12,2,6] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step184101 : Forces 13 101 12 [1,3,0,9,0,11,7,10,5,0,2,6] [] Required := by
  refine splitGap ?_ step271763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271764⟩, True.intro⟩, step271765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184102 : Forces 13 101 12 [1,3,0,9,0,0,7,10,5,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step115838 : Forces 13 101 11 [1,3,0,9,0,0,7,10,5,0,2,6] [] Required := by
  refine splitGap ?_ step184098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184099⟩, True.intro⟩, step184100⟩, step184101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115839 : Forces 13 101 11 [1,3,0,9,0,0,7,0,5,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step62728 : Forces 13 101 10 [1,3,0,9,0,0,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step115834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115835⟩, True.intro⟩, step115836⟩, step115837⟩, True.intro⟩, step115838⟩, True.intro⟩, step115839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115840 : Forces 13 101 11 [1,3,0,0,9,0,7,0,5,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step184103 : Forces 13 101 12 [1,3,10,0,9,0,7,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step184104 : Forces 13 101 12 [1,3,10,11,9,0,7,0,5,0,2,6] [] Required := by
  refine priced 10001 [(513,p 0x32629264a41c99262873103186),(256,p 0x1931492a4a0e4473143188),(257,p 0x193149264a0e4473143188),(256,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step271767 : Forces 13 101 13 [1,3,10,0,9,11,7,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step271768 : Forces 13 101 13 [1,3,10,12,9,11,7,0,5,0,2,6] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step434510 : Forces 13 101 16 [1,3,10,0,9,11,7,12,5,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434511 : Forces 13 101 16 [1,3,10,15,9,11,7,12,5,0,2,6] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step434512 : Forces 13 101 16 [1,3,10,0,9,11,7,12,5,15,2,6] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step409356 : Forces 13 101 15 [1,3,10,0,9,11,7,12,5,0,2,6] [] Required := by
  refine splitGap ?_ step434510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359556 : Forces 13 101 14 [1,3,10,0,9,11,7,12,5,0,2,6] [] Required := by
  refine advance 0 3 ?_ step409356
  decide +kernel

theorem step271769 : Forces 13 101 13 [1,3,10,0,9,11,7,12,5,0,2,6] [] Required := by
  refine advance 1 3 ?_ step359556
  decide +kernel

theorem step271770 : Forces 13 101 13 [1,3,10,0,9,11,7,0,5,12,2,6] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step184105 : Forces 13 101 12 [1,3,10,0,9,11,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step271768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271769⟩, True.intro⟩, step271770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271771 : Forces 13 101 13 [1,3,10,0,9,0,7,11,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step271772 : Forces 13 101 13 [1,3,10,12,9,0,7,11,5,0,2,6] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c73143188),(1,p 0x318c)] ?_
  decide +kernel

theorem step434513 : Forces 13 101 16 [1,3,10,0,9,12,7,11,5,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434514 : Forces 13 101 16 [1,3,10,15,9,12,7,11,5,0,2,6] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step434515 : Forces 13 101 16 [1,3,10,0,9,12,7,11,5,15,2,6] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step409357 : Forces 13 101 15 [1,3,10,0,9,12,7,11,5,0,2,6] [] Required := by
  refine splitGap ?_ step434513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359557 : Forces 13 101 14 [1,3,10,0,9,12,7,11,5,0,2,6] [] Required := by
  refine advance 0 3 ?_ step409357
  decide +kernel

theorem step271773 : Forces 13 101 13 [1,3,10,0,9,12,7,11,5,0,2,6] [] Required := by
  refine advance 1 3 ?_ step359557
  decide +kernel

theorem step271774 : Forces 13 101 13 [1,3,10,0,9,0,7,11,5,12,2,6] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step184106 : Forces 13 101 12 [1,3,10,0,9,0,7,11,5,0,2,6] [] Required := by
  refine splitGap ?_ step271771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step271772⟩, True.intro⟩, step271773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184107 : Forces 13 101 12 [1,3,10,0,9,0,7,0,5,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115841 : Forces 13 101 11 [1,3,10,0,9,0,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184104⟩, True.intro⟩, step184105⟩, True.intro⟩, step184106⟩, True.intro⟩, step184107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184108 : Forces 13 101 12 [1,3,0,10,9,0,7,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184109 : Forces 13 101 12 [1,3,11,10,9,0,7,0,5,0,2,6] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step271775 : Forces 13 101 13 [1,3,0,10,9,11,7,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271776 : Forces 13 101 13 [1,3,12,10,9,11,7,0,5,0,2,6] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step271777 : Forces 13 101 13 [1,3,0,10,9,11,7,12,5,0,2,6] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step271778 : Forces 13 101 13 [1,3,0,10,9,11,7,0,5,12,2,6] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step184110 : Forces 13 101 12 [1,3,0,10,9,11,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271777⟩, True.intro⟩, step271778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184111 : Forces 13 101 12 [1,3,0,10,9,0,7,11,5,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step184112 : Forces 13 101 12 [1,3,0,10,9,0,7,0,5,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115842 : Forces 13 101 11 [1,3,0,10,9,0,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184109⟩, True.intro⟩, True.intro⟩, step184110⟩, True.intro⟩, step184111⟩, True.intro⟩, step184112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184113 : Forces 13 101 12 [1,3,0,0,9,10,7,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step271779 : Forces 13 101 13 [1,3,11,0,9,10,7,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step271780 : Forces 13 101 13 [1,3,11,12,9,10,7,0,5,0,2,6] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step271781 : Forces 13 101 13 [1,3,11,0,9,10,7,12,5,0,2,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step271782 : Forces 13 101 13 [1,3,11,0,9,10,7,0,5,12,2,6] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step184114 : Forces 13 101 12 [1,3,11,0,9,10,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step271780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271781⟩, True.intro⟩, step271782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271783 : Forces 13 101 13 [1,3,0,11,9,10,7,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271784 : Forces 13 101 13 [1,3,12,11,9,10,7,0,5,0,2,6] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step271785 : Forces 13 101 13 [1,3,0,11,9,10,7,12,5,0,2,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step271786 : Forces 13 101 13 [1,3,0,11,9,10,7,0,5,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step184115 : Forces 13 101 12 [1,3,0,11,9,10,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271785⟩, True.intro⟩, step271786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271787 : Forces 13 101 13 [1,3,0,0,9,10,7,11,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271788 : Forces 13 101 13 [1,3,12,0,9,10,7,11,5,0,2,6] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step271789 : Forces 13 101 13 [1,3,0,12,9,10,7,11,5,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step271790 : Forces 13 101 13 [1,3,0,0,9,10,7,11,5,12,2,6] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step184116 : Forces 13 101 12 [1,3,0,0,9,10,7,11,5,0,2,6] [] Required := by
  refine splitGap ?_ step271787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271788⟩, step271789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184117 : Forces 13 101 12 [1,3,0,0,9,10,7,0,5,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step115843 : Forces 13 101 11 [1,3,0,0,9,10,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184114⟩, step184115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184116⟩, True.intro⟩, step184117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115844 : Forces 13 101 11 [1,3,0,0,9,0,7,10,5,0,2,6] [] Required := by
  refine priced 9999 [(794,p 0x19314918a40b51c992628f2c518828c2),(158,p 0xc98a48b520990628f2c518828c2),(159,p 0xe63091c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step115845 : Forces 13 101 11 [1,3,0,0,9,0,7,0,5,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step62729 : Forces 13 101 10 [1,3,0,0,9,0,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step115840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115841⟩, step115842⟩, True.intro⟩, step115843⟩, True.intro⟩, step115844⟩, True.intro⟩, step115845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115846 : Forces 13 101 11 [1,3,0,0,0,9,7,0,5,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step184118 : Forces 13 101 12 [1,3,10,0,0,9,7,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step184119 : Forces 13 101 12 [1,3,10,11,0,9,7,0,5,0,2,6] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step271791 : Forces 13 101 13 [1,3,10,0,11,9,7,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step271792 : Forces 13 101 13 [1,3,10,12,11,9,7,0,5,0,2,6] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step434516 : Forces 13 101 16 [1,3,10,0,11,9,7,12,5,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434517 : Forces 13 101 16 [1,3,10,15,11,9,7,12,5,0,2,6] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step434518 : Forces 13 101 16 [1,3,10,0,11,9,7,12,5,15,2,6] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step409358 : Forces 13 101 15 [1,3,10,0,11,9,7,12,5,0,2,6] [] Required := by
  refine splitGap ?_ step434516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359558 : Forces 13 101 14 [1,3,10,0,11,9,7,12,5,0,2,6] [] Required := by
  refine advance 0 3 ?_ step409358
  decide +kernel

theorem step271793 : Forces 13 101 13 [1,3,10,0,11,9,7,12,5,0,2,6] [] Required := by
  refine advance 1 3 ?_ step359558
  decide +kernel

theorem step271794 : Forces 13 101 13 [1,3,10,0,11,9,7,0,5,12,2,6] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step184120 : Forces 13 101 12 [1,3,10,0,11,9,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step271792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271793⟩, True.intro⟩, step271794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184121 : Forces 13 101 12 [1,3,10,0,0,9,7,11,5,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step184122 : Forces 13 101 12 [1,3,10,0,0,9,7,0,5,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115847 : Forces 13 101 11 [1,3,10,0,0,9,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184119⟩, step184120⟩, True.intro⟩, True.intro⟩, step184121⟩, True.intro⟩, step184122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184123 : Forces 13 101 12 [1,3,0,10,0,9,7,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step184124 : Forces 13 101 12 [1,3,11,10,0,9,7,0,5,0,2,6] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step271795 : Forces 13 101 13 [1,3,0,10,11,9,7,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271796 : Forces 13 101 13 [1,3,12,10,11,9,7,0,5,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step359559 : Forces 13 101 14 [1,3,0,10,11,9,7,12,5,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359560 : Forces 13 101 14 [1,3,13,10,11,9,7,12,5,0,2,6] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step359561 : Forces 13 101 14 [1,3,0,10,11,9,7,12,5,13,2,6] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step271797 : Forces 13 101 13 [1,3,0,10,11,9,7,12,5,0,2,6] [] Required := by
  refine splitGap ?_ step359559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271798 : Forces 13 101 13 [1,3,0,10,11,9,7,0,5,12,2,6] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step184125 : Forces 13 101 12 [1,3,0,10,11,9,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271797⟩, True.intro⟩, step271798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184126 : Forces 13 101 12 [1,3,0,10,0,9,7,11,5,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step184127 : Forces 13 101 12 [1,3,0,10,0,9,7,0,5,11,2,6] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step115848 : Forces 13 101 11 [1,3,0,10,0,9,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184124⟩, True.intro⟩, step184125⟩, True.intro⟩, True.intro⟩, step184126⟩, True.intro⟩, step184127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184128 : Forces 13 101 12 [1,3,0,0,10,9,7,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step271799 : Forces 13 101 13 [1,3,11,0,10,9,7,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step271800 : Forces 13 101 13 [1,3,11,12,10,9,7,0,5,0,2,6] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step271801 : Forces 13 101 13 [1,3,11,0,10,9,7,12,5,0,2,6] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step271802 : Forces 13 101 13 [1,3,11,0,10,9,7,0,5,12,2,6] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step184129 : Forces 13 101 12 [1,3,11,0,10,9,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step271800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271801⟩, True.intro⟩, step271802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271803 : Forces 13 101 13 [1,3,0,11,10,9,7,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271804 : Forces 13 101 13 [1,3,12,11,10,9,7,0,5,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271805 : Forces 13 101 13 [1,3,0,11,10,9,7,12,5,0,2,6] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step271806 : Forces 13 101 13 [1,3,0,11,10,9,7,0,5,12,2,6] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step184130 : Forces 13 101 12 [1,3,0,11,10,9,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271805⟩, True.intro⟩, step271806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184131 : Forces 13 101 12 [1,3,0,0,10,9,7,11,5,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step184132 : Forces 13 101 12 [1,3,0,0,10,9,7,0,5,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step115849 : Forces 13 101 11 [1,3,0,0,10,9,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184129⟩, step184130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184131⟩, True.intro⟩, step184132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184133 : Forces 13 101 12 [1,3,0,0,0,9,7,10,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step184134 : Forces 13 101 12 [1,3,11,0,0,9,7,10,5,0,2,6] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step271807 : Forces 13 101 13 [1,3,0,11,0,9,7,10,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271808 : Forces 13 101 13 [1,3,12,11,0,9,7,10,5,0,2,6] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step359562 : Forces 13 101 14 [1,3,0,11,12,9,7,10,5,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359563 : Forces 13 101 14 [1,3,13,11,12,9,7,10,5,0,2,6] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step359564 : Forces 13 101 14 [1,3,0,11,12,9,7,10,5,13,2,6] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step271809 : Forces 13 101 13 [1,3,0,11,12,9,7,10,5,0,2,6] [] Required := by
  refine splitGap ?_ step359562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271810 : Forces 13 101 13 [1,3,0,11,0,9,7,10,5,12,2,6] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step184135 : Forces 13 101 12 [1,3,0,11,0,9,7,10,5,0,2,6] [] Required := by
  refine splitGap ?_ step271807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271808⟩, True.intro⟩, step271809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271811 : Forces 13 101 13 [1,3,0,0,11,9,7,10,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271812 : Forces 13 101 13 [1,3,12,0,11,9,7,10,5,0,2,6] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step271813 : Forces 13 101 13 [1,3,0,12,11,9,7,10,5,0,2,6] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e34518828c2),(527,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step271814 : Forces 13 101 13 [1,3,0,0,11,9,7,10,5,12,2,6] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step184136 : Forces 13 101 12 [1,3,0,0,11,9,7,10,5,0,2,6] [] Required := by
  refine splitGap ?_ step271811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271812⟩, step271813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184137 : Forces 13 101 12 [1,3,0,0,0,9,7,10,5,11,2,6] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step115850 : Forces 13 101 11 [1,3,0,0,0,9,7,10,5,0,2,6] [] Required := by
  refine splitGap ?_ step184133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184134⟩, step184135⟩, step184136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115851 : Forces 13 101 11 [1,3,0,0,0,9,7,0,5,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step62730 : Forces 13 101 10 [1,3,0,0,0,9,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step115846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115847⟩, step115848⟩, step115849⟩, True.intro⟩, True.intro⟩, step115850⟩, True.intro⟩, step115851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62731 : Forces 13 101 10 [1,3,0,0,0,0,7,9,5,0,2,6] [] Required := by
  refine priced 10001 [(741,p 0x326292314816a3934cf2c518828c2),(370,p 0xc96a4913cb24418820c2),(370,p 0xf2c91c318818c2)] ?_
  decide +kernel

theorem step62732 : Forces 13 101 10 [1,3,0,0,0,0,7,0,5,9,2,6] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step29491 : Forces 13 101 9 [1,3,0,0,0,0,7,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step62726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62727⟩, step62728⟩, step62729⟩, step62730⟩, True.intro⟩, step62731⟩, True.intro⟩, step62732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13601 : Forces 13 101 8 [1,3,0,0,0,0,7,0,5,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29491
  decide +kernel

theorem step13602 : Forces 13 101 8 [1,3,0,0,0,0,0,7,5,0,2,6] [] Required := by
  refine priced 10003 [(249,p 0x64c52462905d34cf34518828c2),(712,p 0x64c52462904d344d2c518828c2),(107,p 0x64c5245a904d344b24418820c2),(71,p 0x44f2c91c318818c2),(249,p 0xf18c61218c6)] ?_
  decide +kernel

theorem step13603 : Forces 13 101 8 [1,3,0,0,0,0,0,0,5,7,2,6] [] Required := by
  refine priced 18 [(1,p 0x194d344f2c518828c2),(1,p 0x134d13cd24418820c2),(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step2493 : Forces 13 101 6 [1,3,0,0,0,0,0,0,0,5,2,0] [] Required := by
  refine priced 10003 [(50,p 0x64c62c63146595d144f2c518828c2),(50,p 0x64c62c631465755144f2c518828c2),(248,p 0x64c62c63146574d144f2c418820c2),(150,p 0x64c62c63146574d13cd2c418820c2),(49,p 0x64c62c63146534d13cd24418820c2),(150,p 0x64c62c63146534513cd24418820c2),(1019,p 0x64c62c63145d344f34b24318818c2),(349,p 0x64c62c63144d344f34b1c318818c2),(1020,p 0xc98c58c62889e6962108)] ?_
  decide +kernel

theorem step6417 : Forces 13 101 7 [1,3,0,0,0,0,0,0,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0x196594d344f2c518828c2),(1,p 0x196534d13cd24418820c2),(1,p 0x194d344f34b1c318818c2)] ?_
  decide +kernel

theorem step6418 : Forces 13 101 7 [1,3,6,0,0,0,0,0,0,0,2,5] [] Required := by
  refine priced 10002 [(1429,p 0xcae9a279a58841842082102),(1428,p 0xba68a269a2108),(1429,p 0x2689e6962108),(1428,p 0x1321081a294a)] ?_
  decide +kernel

theorem step29492 : Forces 13 101 9 [1,3,0,6,0,0,0,0,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step29493 : Forces 13 101 9 [1,3,8,6,0,0,0,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x6596534d11ca40a51852882942),(1,p 0xcb29a689e3148),(1,p 0xca69a279a2948)] ?_
  decide +kernel

end Pure13L101
