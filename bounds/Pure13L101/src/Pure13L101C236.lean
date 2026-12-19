import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11412 : Forces 13 101 8 [1,4,0,2,7,0,0,6,0,0,0,3] [] Required := by
  refine priced 10002 [(175,p 0xcb2c9894174c8314418834618830c2),(176,p 0xcb2c9894154c8314418834618830c2),(409,p 0xcb2c98941544831441882c518828c2),(176,p 0xcb2c96941544831441882c518828c2),(58,p 0xcb2b94941134631431882c518828c2)] ?_
  decide +kernel

theorem step25249 : Forces 13 101 9 [1,4,0,2,0,7,0,6,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step25250 : Forces 13 101 9 [1,4,8,2,0,7,0,6,0,0,0,3] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0a92731118a40c51852882942),(222,p 0x65964c4a0992731118a40c51852882942),(126,p 0x65964b4a0990731118a40a51852882942),(159,p 0x6595ca4a0990731114a40a51852882942),(601,p 0x32ca64a50448398314a),(32,p 0xcb2992940839c294a),(31,p 0x32a92948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step25251 : Forces 13 101 9 [1,4,0,2,8,7,0,6,0,0,0,3] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step55914 : Forces 13 101 10 [1,4,0,2,0,7,8,6,0,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step55915 : Forces 13 101 10 [1,4,9,2,0,7,8,6,0,0,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step55916 : Forces 13 101 10 [1,4,0,2,9,7,8,6,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step55917 : Forces 13 101 10 [1,4,0,2,0,7,8,6,9,0,0,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step55918 : Forces 13 101 10 [1,4,0,2,0,7,8,6,0,9,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0x19316a2a4a5025271a314824418820c2)] ?_
  decide +kernel

theorem step107765 : Forces 13 101 11 [1,4,0,2,0,7,8,6,0,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step107766 : Forces 13 101 11 [1,4,10,2,0,7,8,6,0,0,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107767 : Forces 13 101 11 [1,4,0,2,10,7,8,6,0,0,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107768 : Forces 13 101 11 [1,4,0,2,0,7,8,6,10,0,9,3] [] Required := by
  refine priced 10003 [(556,p 0x64c524629029472241482c518828c2),(555,p 0x325a9229481e314824418820c2),(278,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step174029 : Forces 13 101 12 [1,4,0,2,0,7,8,6,0,10,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step174030 : Forces 13 101 12 [1,4,11,2,0,7,8,6,0,10,9,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step174031 : Forces 13 101 12 [1,4,0,2,11,7,8,6,0,10,9,3] [] Required := by
  refine priced 10000 [(455,p 0xc98940a49c4a4c34618830c2),(454,p 0xc98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step174032 : Forces 13 101 12 [1,4,0,2,0,7,8,6,11,10,9,3] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step107769 : Forces 13 101 11 [1,4,0,2,0,7,8,6,0,10,9,3] [] Required := by
  refine splitGap ?_ step174029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174030⟩, True.intro⟩, step174031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55919 : Forces 13 101 10 [1,4,0,2,0,7,8,6,0,0,9,3] [] Required := by
  refine splitGap ?_ step107765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107766⟩, True.intro⟩, step107767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107768⟩, step107769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25252 : Forces 13 101 9 [1,4,0,2,0,7,8,6,0,0,0,3] [] Required := by
  refine splitGap ?_ step55914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55915⟩, True.intro⟩, step55916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55917⟩, step55918⟩, step55919⟩, True.intro⟩
  decide +kernel

theorem step25253 : Forces 13 101 9 [1,4,0,2,0,7,0,6,8,0,0,3] [] Required := by
  refine priced 10004 [(556,p 0x659314918a41528e622414834618830c2),(555,p 0x659314914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step55920 : Forces 13 101 10 [1,4,0,2,0,7,0,6,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55921 : Forces 13 101 10 [1,4,9,2,0,7,0,6,0,8,0,3] [] Required := by
  refine priced 10003 [(198,p 0x3262d464c4a0c96731120a41051862883142),(39,p 0x3262d464c4a0b92730f1ca40e51852882942),(237,p 0x3262d464b4a0a90730f18a40c51852882942),(40,p 0xc98b5192d282641cc3c62903146),(277,p 0xc98b51925282641cc3c62902946),(39,p 0xc98b51925282641cc3462902946),(296,p 0xc98b51525282241cc3452902946),(317,p 0x64c5a8a92941120e61a2948)] ?_
  decide +kernel

theorem step55922 : Forces 13 101 10 [1,4,0,2,9,7,0,6,0,8,0,3] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step55923 : Forces 13 101 10 [1,4,0,2,0,7,9,6,0,8,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0x19316a2a4a5025271a314824418820c2)] ?_
  decide +kernel

theorem step55924 : Forces 13 101 10 [1,4,0,2,0,7,0,6,9,8,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step107770 : Forces 13 101 11 [1,4,0,2,0,7,0,6,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107771 : Forces 13 101 11 [1,4,10,2,0,7,0,6,0,8,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107772 : Forces 13 101 11 [1,4,0,2,10,7,0,6,0,8,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107773 : Forces 13 101 11 [1,4,0,2,0,7,10,6,0,8,9,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step107774 : Forces 13 101 11 [1,4,0,2,0,7,0,6,10,8,9,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step55925 : Forces 13 101 10 [1,4,0,2,0,7,0,6,0,8,9,3] [] Required := by
  refine splitGap ?_ step107770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107771⟩, True.intro⟩, step107772⟩, True.intro⟩, step107773⟩, True.intro⟩, step107774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25254 : Forces 13 101 9 [1,4,0,2,0,7,0,6,0,8,0,3] [] Required := by
  refine splitGap ?_ step55920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55921⟩, True.intro⟩, step55922⟩, True.intro⟩, step55923⟩, True.intro⟩, step55924⟩, True.intro⟩, step55925⟩, True.intro⟩
  decide +kernel

theorem step55926 : Forces 13 101 10 [1,4,0,2,0,7,0,6,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55927 : Forces 13 101 10 [1,4,9,2,0,7,0,6,0,0,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55928 : Forces 13 101 10 [1,4,0,2,9,7,0,6,0,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step107775 : Forces 13 101 11 [1,4,0,2,0,7,9,6,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step107776 : Forces 13 101 11 [1,4,10,2,0,7,9,6,0,0,8,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step107777 : Forces 13 101 11 [1,4,0,2,10,7,9,6,0,0,8,3] [] Required := by
  refine priced 10001 [(417,p 0x32c96940949c4a4c34518828c2),(833,p 0x196494a04a4e2c418820c2),(1250,p 0x2a4a52),(417,p 0x5294)] ?_
  decide +kernel

theorem step107778 : Forces 13 101 11 [1,4,0,2,0,7,9,6,10,0,8,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step262264 : Forces 13 101 13 [1,4,0,2,0,7,9,6,0,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262265 : Forces 13 101 13 [1,4,12,2,0,7,9,6,0,10,8,3] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step262266 : Forces 13 101 13 [1,4,0,2,12,7,9,6,0,10,8,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step262267 : Forces 13 101 13 [1,4,0,2,0,7,9,6,12,10,8,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step174033 : Forces 13 101 12 [1,4,0,2,0,7,9,6,0,10,8,3] [] Required := by
  refine splitGap ?_ step262264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262265⟩, True.intro⟩, step262266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107779 : Forces 13 101 11 [1,4,0,2,0,7,9,6,0,10,8,3] [] Required := by
  refine advance 10 12 ?_ step174033
  decide +kernel

theorem step55929 : Forces 13 101 10 [1,4,0,2,0,7,9,6,0,0,8,3] [] Required := by
  refine splitGap ?_ step107775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107776⟩, True.intro⟩, step107777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107778⟩, step107779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55930 : Forces 13 101 10 [1,4,0,2,0,7,0,6,9,0,8,3] [] Required := by
  refine priced 16 [(1,p 0x19314918a41524e622414834518828c2),(1,p 0x192d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step107780 : Forces 13 101 11 [1,4,0,2,0,7,0,6,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107781 : Forces 13 101 11 [1,4,10,2,0,7,0,6,0,9,8,3] [] Required := by
  refine collision 0 4 9 11 17 ?_
  decide +kernel

theorem step107782 : Forces 13 101 11 [1,4,0,2,10,7,0,6,0,9,8,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step107783 : Forces 13 101 11 [1,4,0,2,0,7,10,6,0,9,8,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step107784 : Forces 13 101 11 [1,4,0,2,0,7,0,6,10,9,8,3] [] Required := by
  refine priced 33 [(2,p 0x1524e622414834518828c2),(1,p 0x1324e61a31482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step55931 : Forces 13 101 10 [1,4,0,2,0,7,0,6,0,9,8,3] [] Required := by
  refine splitGap ?_ step107780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107781⟩, True.intro⟩, step107782⟩, True.intro⟩, step107783⟩, True.intro⟩, step107784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25255 : Forces 13 101 9 [1,4,0,2,0,7,0,6,0,0,8,3] [] Required := by
  refine splitGap ?_ step55926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55927⟩, True.intro⟩, step55928⟩, True.intro⟩, step55929⟩, True.intro⟩, step55930⟩, step55931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11413 : Forces 13 101 8 [1,4,0,2,0,7,0,6,0,0,0,3] [] Required := by
  refine splitGap ?_ step25249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25250⟩, True.intro⟩, step25251⟩, True.intro⟩, step25252⟩, True.intro⟩, step25253⟩, step25254⟩, step25255⟩, True.intro⟩
  decide +kernel

theorem step25256 : Forces 13 101 9 [1,4,0,2,0,0,7,6,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step25257 : Forces 13 101 9 [1,4,8,2,0,0,7,6,0,0,0,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step25258 : Forces 13 101 9 [1,4,0,2,8,0,7,6,0,0,0,3] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0524e4c831441882c518828c2),(186,p 0x65964b4a0524e4c831441882c518828c2),(370,p 0x65964b4a04a4e4c831439882c518828c2),(185,p 0x6595494a04a4e44731431882c518828c2),(926,p 0x2e5294)] ?_
  decide +kernel

theorem step55932 : Forces 13 101 10 [1,4,0,2,0,8,7,6,0,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step55933 : Forces 13 101 10 [1,4,9,2,0,8,7,6,0,0,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step55934 : Forces 13 101 10 [1,4,0,2,9,8,7,6,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step55935 : Forces 13 101 10 [1,4,0,2,0,8,7,6,9,0,0,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step55936 : Forces 13 101 10 [1,4,0,2,0,8,7,6,0,9,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0x19316a2a4a5025271a314824418820c2)] ?_
  decide +kernel

theorem step107785 : Forces 13 101 11 [1,4,0,2,0,8,7,6,0,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step107786 : Forces 13 101 11 [1,4,10,2,0,8,7,6,0,0,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107787 : Forces 13 101 11 [1,4,0,2,10,8,7,6,0,0,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107788 : Forces 13 101 11 [1,4,0,2,0,8,7,6,10,0,9,3] [] Required := by
  refine priced 10003 [(556,p 0x64c524629029472241482c518828c2),(555,p 0x325a9229481e314824418820c2),(278,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step174034 : Forces 13 101 12 [1,4,0,2,0,8,7,6,0,10,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step174035 : Forces 13 101 12 [1,4,11,2,0,8,7,6,0,10,9,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step174036 : Forces 13 101 12 [1,4,0,2,11,8,7,6,0,10,9,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step174037 : Forces 13 101 12 [1,4,0,2,0,8,7,6,11,10,9,3] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step107789 : Forces 13 101 11 [1,4,0,2,0,8,7,6,0,10,9,3] [] Required := by
  refine splitGap ?_ step174034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174035⟩, True.intro⟩, step174036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55937 : Forces 13 101 10 [1,4,0,2,0,8,7,6,0,0,9,3] [] Required := by
  refine splitGap ?_ step107785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107786⟩, True.intro⟩, step107787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107788⟩, step107789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25259 : Forces 13 101 9 [1,4,0,2,0,8,7,6,0,0,0,3] [] Required := by
  refine splitGap ?_ step55932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55933⟩, True.intro⟩, step55934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55935⟩, step55936⟩, step55937⟩, True.intro⟩
  decide +kernel

theorem step25260 : Forces 13 101 9 [1,4,0,2,0,0,7,6,8,0,0,3] [] Required := by
  refine priced 10002 [(698,p 0x659314916a40a51c9a241482c518828c2),(232,p 0x659314916a40a51c99e31482c418820c2),(117,p 0x32c94a48a52099a314824418820c2),(116,p 0x32c94a48a520896294824418820c2),(116,p 0x1964a524896294824418820c2)] ?_
  decide +kernel

theorem step55938 : Forces 13 101 10 [1,4,0,2,0,0,7,6,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step55939 : Forces 13 101 10 [1,4,9,2,0,0,7,6,0,8,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step55940 : Forces 13 101 10 [1,4,0,2,9,0,7,6,0,8,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step55941 : Forces 13 101 10 [1,4,0,2,0,9,7,6,0,8,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0x19316a2a4a5025271a314824418820c2)] ?_
  decide +kernel

theorem step55942 : Forces 13 101 10 [1,4,0,2,0,0,7,6,9,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step107790 : Forces 13 101 11 [1,4,0,2,0,0,7,6,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107791 : Forces 13 101 11 [1,4,10,2,0,0,7,6,0,8,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107792 : Forces 13 101 11 [1,4,0,2,10,0,7,6,0,8,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107793 : Forces 13 101 11 [1,4,0,2,0,10,7,6,0,8,9,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step107794 : Forces 13 101 11 [1,4,0,2,0,0,7,6,10,8,9,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step55943 : Forces 13 101 10 [1,4,0,2,0,0,7,6,0,8,9,3] [] Required := by
  refine splitGap ?_ step107790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107791⟩, True.intro⟩, step107792⟩, step107793⟩, True.intro⟩, True.intro⟩, step107794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25261 : Forces 13 101 9 [1,4,0,2,0,0,7,6,0,8,0,3] [] Required := by
  refine splitGap ?_ step55938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55939⟩, True.intro⟩, step55940⟩, step55941⟩, True.intro⟩, True.intro⟩, step55942⟩, True.intro⟩, step55943⟩, True.intro⟩
  decide +kernel

theorem step55944 : Forces 13 101 10 [1,4,0,2,0,0,7,6,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step55945 : Forces 13 101 10 [1,4,9,2,0,0,7,6,0,0,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55946 : Forces 13 101 10 [1,4,0,2,9,0,7,6,0,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step107795 : Forces 13 101 11 [1,4,0,2,0,9,7,6,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step107796 : Forces 13 101 11 [1,4,10,2,0,9,7,6,0,0,8,3] [] Required := by
  refine collision 1 4 5 7 16 ?_
  decide +kernel

theorem step107797 : Forces 13 101 11 [1,4,0,2,10,9,7,6,0,0,8,3] [] Required := by
  refine priced 10001 [(417,p 0x32c96940949c4a4c34518828c2),(833,p 0x196494a04a4e2c418820c2),(1250,p 0x2a4a52),(417,p 0x5294)] ?_
  decide +kernel

theorem step107798 : Forces 13 101 11 [1,4,0,2,0,9,7,6,10,0,8,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step262268 : Forces 13 101 13 [1,4,0,2,0,9,7,6,0,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262269 : Forces 13 101 13 [1,4,12,2,0,9,7,6,0,10,8,3] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step262270 : Forces 13 101 13 [1,4,0,2,12,9,7,6,0,10,8,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step262271 : Forces 13 101 13 [1,4,0,2,0,9,7,6,12,10,8,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step174038 : Forces 13 101 12 [1,4,0,2,0,9,7,6,0,10,8,3] [] Required := by
  refine splitGap ?_ step262268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262269⟩, True.intro⟩, step262270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107799 : Forces 13 101 11 [1,4,0,2,0,9,7,6,0,10,8,3] [] Required := by
  refine advance 10 12 ?_ step174038
  decide +kernel

theorem step55947 : Forces 13 101 10 [1,4,0,2,0,9,7,6,0,0,8,3] [] Required := by
  refine splitGap ?_ step107795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107796⟩, True.intro⟩, step107797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107798⟩, step107799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55948 : Forces 13 101 10 [1,4,0,2,0,0,7,6,9,0,8,3] [] Required := by
  refine priced 9999 [(85,p 0x19314918a40c51caa241482c518828c2),(684,p 0x19314918a40a51c9a241482c518828c2),(513,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step107800 : Forces 13 101 11 [1,4,0,2,0,0,7,6,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107801 : Forces 13 101 11 [1,4,10,2,0,0,7,6,0,9,8,3] [] Required := by
  refine collision 0 4 9 11 17 ?_
  decide +kernel

theorem step107802 : Forces 13 101 11 [1,4,0,2,10,0,7,6,0,9,8,3] [] Required := by
  refine priced 4999 [(345,p 0x64b4a0524e4c8314418834518828c2),(172,p 0x64b4a0524e44731439882c518828c2)] ?_
  decide +kernel

theorem step107803 : Forces 13 101 11 [1,4,0,2,0,10,7,6,0,9,8,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step107804 : Forces 13 101 11 [1,4,0,2,0,0,7,6,10,9,8,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step55949 : Forces 13 101 10 [1,4,0,2,0,0,7,6,0,9,8,3] [] Required := by
  refine splitGap ?_ step107800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107801⟩, True.intro⟩, step107802⟩, step107803⟩, True.intro⟩, True.intro⟩, step107804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25262 : Forces 13 101 9 [1,4,0,2,0,0,7,6,0,0,8,3] [] Required := by
  refine splitGap ?_ step55944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55945⟩, True.intro⟩, step55946⟩, step55947⟩, True.intro⟩, True.intro⟩, step55948⟩, step55949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11414 : Forces 13 101 8 [1,4,0,2,0,0,7,6,0,0,0,3] [] Required := by
  refine splitGap ?_ step25256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25257⟩, True.intro⟩, step25258⟩, step25259⟩, True.intro⟩, True.intro⟩, step25260⟩, step25261⟩, step25262⟩, True.intro⟩
  decide +kernel

theorem step11415 : Forces 13 101 8 [1,4,0,2,0,0,0,6,7,0,0,3] [] Required := by
  refine priced 10000 [(133,p 0xcb2629231482a9a2414834618830c2),(267,p 0xcb2629231482a9a241482c518828c2),(400,p 0xcb2629231482a99e39482c518828c2),(400,p 0xcb2529229482689a314824418820c2),(400,p 0xb5ac318c)] ?_
  decide +kernel

theorem step25263 : Forces 13 101 9 [1,4,0,2,0,0,0,6,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step25264 : Forces 13 101 9 [1,4,8,2,0,0,0,6,0,7,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step25265 : Forces 13 101 9 [1,4,0,2,8,0,0,6,0,7,0,3] [] Required := by
  refine priced 10002 [(256,p 0x64c5a8c9894154c8314418834618830c2),(513,p 0x64c5a8c98941544831441882c518828c2),(257,p 0x64c5a8c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step55950 : Forces 13 101 10 [1,4,0,2,0,8,0,6,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55951 : Forces 13 101 10 [1,4,9,2,0,8,0,6,0,7,0,3] [] Required := by
  refine priced 10000 [(588,p 0x19316a32625054839888e520528c2944),(588,p 0x64c5a8b94941120e61e3148),(589,p 0x19316a1494911ce61a2948)] ?_
  decide +kernel

theorem step55952 : Forces 13 101 10 [1,4,0,2,9,8,0,6,0,7,0,3] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step55953 : Forces 13 101 10 [1,4,0,2,0,8,9,6,0,7,0,3] [] Required := by
  refine priced 10001 [(625,p 0x3262d464c4a0524e292622414834518828c2),(313,p 0x19316a2a525025271a314824418820c2),(312,p 0xc98b51525281a314824418820c2)] ?_
  decide +kernel

theorem step55954 : Forces 13 101 10 [1,4,0,2,0,8,0,6,9,7,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step107805 : Forces 13 101 11 [1,4,0,2,0,8,0,6,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107806 : Forces 13 101 11 [1,4,10,2,0,8,0,6,0,7,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107807 : Forces 13 101 11 [1,4,0,2,10,8,0,6,0,7,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step107808 : Forces 13 101 11 [1,4,0,2,0,8,10,6,0,7,9,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step107809 : Forces 13 101 11 [1,4,0,2,0,8,0,6,10,7,9,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step55955 : Forces 13 101 10 [1,4,0,2,0,8,0,6,0,7,9,3] [] Required := by
  refine splitGap ?_ step107805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107806⟩, True.intro⟩, step107807⟩, True.intro⟩, step107808⟩, True.intro⟩, step107809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25266 : Forces 13 101 9 [1,4,0,2,0,8,0,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step55950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55951⟩, True.intro⟩, step55952⟩, True.intro⟩, step55953⟩, True.intro⟩, step55954⟩, True.intro⟩, step55955⟩, True.intro⟩
  decide +kernel

theorem step55956 : Forces 13 101 10 [1,4,0,2,0,0,8,6,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step55957 : Forces 13 101 10 [1,4,9,2,0,0,8,6,0,7,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step55958 : Forces 13 101 10 [1,4,0,2,9,0,8,6,0,7,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step55959 : Forces 13 101 10 [1,4,0,2,0,9,8,6,0,7,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e252622414834518828c2),(1,p 0x19316a2a525025271a314824418820c2)] ?_
  decide +kernel

theorem step55960 : Forces 13 101 10 [1,4,0,2,0,0,8,6,9,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step107810 : Forces 13 101 11 [1,4,0,2,0,0,8,6,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107811 : Forces 13 101 11 [1,4,10,2,0,0,8,6,0,7,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step107812 : Forces 13 101 11 [1,4,0,2,10,0,8,6,0,7,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step174039 : Forces 13 101 12 [1,4,0,2,0,10,8,6,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step174040 : Forces 13 101 12 [1,4,11,2,0,10,8,6,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step174041 : Forces 13 101 12 [1,4,0,2,11,10,8,6,0,7,9,3] [] Required := by
  refine priced 10000 [(455,p 0xc98940a49c4a4c34618830c2),(454,p 0xc98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step174042 : Forces 13 101 12 [1,4,0,2,0,10,8,6,11,7,9,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step107813 : Forces 13 101 11 [1,4,0,2,0,10,8,6,0,7,9,3] [] Required := by
  refine splitGap ?_ step174039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174040⟩, True.intro⟩, step174041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107814 : Forces 13 101 11 [1,4,0,2,0,0,8,6,10,7,9,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step55961 : Forces 13 101 10 [1,4,0,2,0,0,8,6,0,7,9,3] [] Required := by
  refine splitGap ?_ step107810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107811⟩, True.intro⟩, step107812⟩, step107813⟩, True.intro⟩, True.intro⟩, step107814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25267 : Forces 13 101 9 [1,4,0,2,0,0,8,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step55956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55957⟩, True.intro⟩, step55958⟩, step55959⟩, True.intro⟩, True.intro⟩, step55960⟩, True.intro⟩, step55961⟩, True.intro⟩
  decide +kernel

theorem step25268 : Forces 13 101 9 [1,4,0,2,0,0,0,6,8,7,0,3] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step55962 : Forces 13 101 10 [1,4,0,2,0,0,0,6,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step55963 : Forces 13 101 10 [1,4,9,2,0,0,0,6,0,7,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55964 : Forces 13 101 10 [1,4,0,2,9,0,0,6,0,7,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step107815 : Forces 13 101 11 [1,4,0,2,0,9,0,6,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107816 : Forces 13 101 11 [1,4,10,2,0,9,0,6,0,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step107817 : Forces 13 101 11 [1,4,0,2,10,9,0,6,0,7,8,3] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a92730839441c834618830c2),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step262272 : Forces 13 101 13 [1,4,0,2,0,9,10,6,0,7,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262273 : Forces 13 101 13 [1,4,12,2,0,9,10,6,0,7,8,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step262274 : Forces 13 101 13 [1,4,0,2,12,9,10,6,0,7,8,3] [] Required := by
  refine priced 10000 [(455,p 0xc98940a49c4a4c34618830c2),(454,p 0xc98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step262275 : Forces 13 101 13 [1,4,0,2,0,9,10,6,12,7,8,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step174043 : Forces 13 101 12 [1,4,0,2,0,9,10,6,0,7,8,3] [] Required := by
  refine splitGap ?_ step262272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262273⟩, True.intro⟩, step262274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107818 : Forces 13 101 11 [1,4,0,2,0,9,10,6,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step174043
  decide +kernel

theorem step107819 : Forces 13 101 11 [1,4,0,2,0,9,0,6,10,7,8,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step55965 : Forces 13 101 10 [1,4,0,2,0,9,0,6,0,7,8,3] [] Required := by
  refine splitGap ?_ step107815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107816⟩, True.intro⟩, step107817⟩, True.intro⟩, step107818⟩, True.intro⟩, step107819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55966 : Forces 13 101 10 [1,4,0,2,0,0,9,6,0,7,8,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step55967 : Forces 13 101 10 [1,4,0,2,0,0,0,6,9,7,8,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step25269 : Forces 13 101 9 [1,4,0,2,0,0,0,6,0,7,8,3] [] Required := by
  refine splitGap ?_ step55962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55963⟩, True.intro⟩, step55964⟩, step55965⟩, step55966⟩, True.intro⟩, step55967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11416 : Forces 13 101 8 [1,4,0,2,0,0,0,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step25263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25264⟩, True.intro⟩, step25265⟩, step25266⟩, step25267⟩, True.intro⟩, step25268⟩, True.intro⟩, step25269⟩, True.intro⟩
  decide +kernel

end Pure13L101
