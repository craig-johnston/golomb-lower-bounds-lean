import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43744 : Forces 13 101 9 [2,1,0,0,0,7,0,4,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step43745 : Forces 13 101 9 [2,1,8,0,0,7,0,4,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step90840 : Forces 13 101 10 [2,1,0,8,0,7,0,4,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step90841 : Forces 13 101 10 [2,1,9,8,0,7,0,4,0,0,6,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step90842 : Forces 13 101 10 [2,1,0,8,9,7,0,4,0,0,6,5] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step154010 : Forces 13 101 11 [2,1,0,8,0,7,9,4,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step154011 : Forces 13 101 11 [2,1,10,8,0,7,9,4,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154012 : Forces 13 101 11 [2,1,0,8,10,7,9,4,0,0,6,5] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step154013 : Forces 13 101 11 [2,1,0,8,0,7,9,4,10,0,6,5] [] Required := by
  refine priced 10003 [(455,p 0x64c524629029472241482c518828c2),(227,p 0x32629229481e39482c518820c2),(227,p 0x32629229481e394824418820c2),(455,p 0x192d491a314824418820c2)] ?_
  decide +kernel

theorem step154014 : Forces 13 101 11 [2,1,0,8,0,7,9,4,0,10,6,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step90843 : Forces 13 101 10 [2,1,0,8,0,7,9,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step154010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154011⟩, True.intro⟩, step154012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154013⟩, step154014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90844 : Forces 13 101 10 [2,1,0,8,0,7,0,4,9,0,6,5] [] Required := by
  refine priced 10003 [(556,p 0x19314918a41524e622394834618830c2),(555,p 0x19314916a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step154015 : Forces 13 101 11 [2,1,0,8,0,7,0,4,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154016 : Forces 13 101 11 [2,1,10,8,0,7,0,4,0,9,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154017 : Forces 13 101 11 [2,1,0,8,10,7,0,4,0,9,6,5] [] Required := by
  refine priced 9998 [(167,p 0x64c4a0c96730939441c834618830c2),(666,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step331095 : Forces 13 101 13 [2,1,0,8,0,7,10,4,0,9,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331096 : Forces 13 101 13 [2,1,12,8,0,7,10,4,0,9,6,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step331097 : Forces 13 101 13 [2,1,0,8,12,7,10,4,0,9,6,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step331098 : Forces 13 101 13 [2,1,0,8,0,7,10,4,12,9,6,5] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step235347 : Forces 13 101 12 [2,1,0,8,0,7,10,4,0,9,6,5] [] Required := by
  refine splitGap ?_ step331095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331096⟩, True.intro⟩, step331097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154018 : Forces 13 101 11 [2,1,0,8,0,7,10,4,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step235347
  decide +kernel

theorem step154019 : Forces 13 101 11 [2,1,0,8,0,7,0,4,10,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step90845 : Forces 13 101 10 [2,1,0,8,0,7,0,4,0,9,6,5] [] Required := by
  refine splitGap ?_ step154015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154016⟩, True.intro⟩, step154017⟩, True.intro⟩, step154018⟩, True.intro⟩, step154019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43746 : Forces 13 101 9 [2,1,0,8,0,7,0,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step90840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90841⟩, True.intro⟩, step90842⟩, True.intro⟩, step90843⟩, True.intro⟩, step90844⟩, step90845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90846 : Forces 13 101 10 [2,1,0,0,8,7,0,4,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step90847 : Forces 13 101 10 [2,1,9,0,8,7,0,4,0,0,6,5] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0990730839468c41862083102),(2,p 0xca64a504473982908),(1,p 0x2e992940839c2108),(2,p 0x2a992940839c2108),(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step90848 : Forces 13 101 10 [2,1,0,9,8,7,0,4,0,0,6,5] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step90849 : Forces 13 101 10 [2,1,0,0,8,7,9,4,0,0,6,5] [] Required := by
  refine priced 10006 [(222,p 0x1964c4a0624e2d2614929134618830c2),(334,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step90850 : Forces 13 101 10 [2,1,0,0,8,7,0,4,9,0,6,5] [] Required := by
  refine priced 51 [(3,p 0x19314918a41524e612728f34618830c2),(2,p 0x19314918a41324e610728d24418820c2),(1,p 0x1729491e39cc1c318818c2)] ?_
  decide +kernel

theorem step90851 : Forces 13 101 10 [2,1,0,0,8,7,0,4,0,9,6,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step43747 : Forces 13 101 9 [2,1,0,0,8,7,0,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step90846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90847⟩, step90848⟩, True.intro⟩, True.intro⟩, step90849⟩, True.intro⟩, step90850⟩, step90851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43748 : Forces 13 101 9 [2,1,0,0,0,7,8,4,0,0,6,5] [] Required := by
  refine priced 6 [(1,p 0x195ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step43749 : Forces 13 101 9 [2,1,0,0,0,7,0,4,8,0,6,5] [] Required := by
  refine priced 10000 [(321,p 0x32629231482a51cc4cf34618830c2),(53,p 0x32629231482a49cc44d34618830c2),(268,p 0x32629231482649cc44d2c518820c2),(481,p 0x32629229482649cc3cd24418820c2),(160,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step90852 : Forces 13 101 10 [2,1,0,0,0,7,0,4,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step90853 : Forces 13 101 10 [2,1,9,0,0,7,0,4,0,8,6,5] [] Required := by
  refine priced 5 [(1,p 0x54a4a0890730d2c420c2104),(1,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step154020 : Forces 13 101 11 [2,1,0,9,0,7,0,4,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154021 : Forces 13 101 11 [2,1,10,9,0,7,0,4,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154022 : Forces 13 101 11 [2,1,0,9,10,7,0,4,0,8,6,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step154023 : Forces 13 101 11 [2,1,0,9,0,7,10,4,0,8,6,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step154024 : Forces 13 101 11 [2,1,0,9,0,7,0,4,10,8,6,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step90854 : Forces 13 101 10 [2,1,0,9,0,7,0,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step154020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154021⟩, True.intro⟩, step154022⟩, True.intro⟩, step154023⟩, True.intro⟩, step154024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154025 : Forces 13 101 11 [2,1,0,0,9,7,0,4,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step154026 : Forces 13 101 11 [2,1,10,0,9,7,0,4,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154027 : Forces 13 101 11 [2,1,0,10,9,7,0,4,0,8,6,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step154028 : Forces 13 101 11 [2,1,0,0,9,7,10,4,0,8,6,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step154029 : Forces 13 101 11 [2,1,0,0,9,7,0,4,10,8,6,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step90855 : Forces 13 101 10 [2,1,0,0,9,7,0,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step154025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154026⟩, step154027⟩, True.intro⟩, True.intro⟩, step154028⟩, True.intro⟩, step154029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154030 : Forces 13 101 11 [2,1,0,0,0,7,9,4,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step154031 : Forces 13 101 11 [2,1,10,0,0,7,9,4,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step331099 : Forces 13 101 13 [2,1,0,10,0,7,9,4,0,8,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331100 : Forces 13 101 13 [2,1,12,10,0,7,9,4,0,8,6,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step331101 : Forces 13 101 13 [2,1,0,10,12,7,9,4,0,8,6,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step331102 : Forces 13 101 13 [2,1,0,10,0,7,9,4,12,8,6,5] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step235348 : Forces 13 101 12 [2,1,0,10,0,7,9,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step331099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331100⟩, True.intro⟩, step331101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154032 : Forces 13 101 11 [2,1,0,10,0,7,9,4,0,8,6,5] [] Required := by
  refine advance 10 12 ?_ step235348
  decide +kernel

theorem step154033 : Forces 13 101 11 [2,1,0,0,10,7,9,4,0,8,6,5] [] Required := by
  refine priced 10003 [(667,p 0x32625029271293112c518828c2),(1333,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step154034 : Forces 13 101 11 [2,1,0,0,0,7,9,4,10,8,6,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step90856 : Forces 13 101 10 [2,1,0,0,0,7,9,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step154030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154031⟩, step154032⟩, step154033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90857 : Forces 13 101 10 [2,1,0,0,0,7,0,4,9,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step43750 : Forces 13 101 9 [2,1,0,0,0,7,0,4,0,8,6,5] [] Required := by
  refine splitGap ?_ step90852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90853⟩, step90854⟩, step90855⟩, True.intro⟩, step90856⟩, True.intro⟩, step90857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19540 : Forces 13 101 8 [2,1,0,0,0,7,0,4,0,0,6,5] [] Required := by
  refine splitGap ?_ step43744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43745⟩, step43746⟩, step43747⟩, True.intro⟩, step43748⟩, True.intro⟩, step43749⟩, step43750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19541 : Forces 13 101 8 [2,1,0,0,0,0,7,4,0,0,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step19542 : Forces 13 101 8 [2,1,0,0,0,0,0,4,7,0,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step43751 : Forces 13 101 9 [2,1,0,0,0,0,0,4,0,7,6,5] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step43752 : Forces 13 101 9 [2,1,8,0,0,0,0,4,0,7,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step90858 : Forces 13 101 10 [2,1,0,8,0,0,0,4,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step90859 : Forces 13 101 10 [2,1,9,8,0,0,0,4,0,7,6,5] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step90860 : Forces 13 101 10 [2,1,0,8,9,0,0,4,0,7,6,5] [] Required := by
  refine priced 10002 [(175,p 0xc9894154c8314418834618830c2),(351,p 0xc9894154c831441882c518828c2),(527,p 0xc96941344831439882c518828c2)] ?_
  decide +kernel

theorem step154035 : Forces 13 101 11 [2,1,0,8,0,9,0,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154036 : Forces 13 101 11 [2,1,10,8,0,9,0,4,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154037 : Forces 13 101 11 [2,1,0,8,10,9,0,4,0,7,6,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step331103 : Forces 13 101 13 [2,1,0,8,0,9,10,4,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331104 : Forces 13 101 13 [2,1,12,8,0,9,10,4,0,7,6,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443108 : Forces 13 101 16 [2,1,0,8,12,9,10,4,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443109 : Forces 13 101 16 [2,1,15,8,12,9,10,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step443110 : Forces 13 101 16 [2,1,0,8,12,9,10,4,15,7,6,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step428815 : Forces 13 101 15 [2,1,0,8,12,9,10,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step443108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395354 : Forces 13 101 14 [2,1,0,8,12,9,10,4,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step428815
  decide +kernel

theorem step331105 : Forces 13 101 13 [2,1,0,8,12,9,10,4,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step395354
  decide +kernel

theorem step331106 : Forces 13 101 13 [2,1,0,8,0,9,10,4,12,7,6,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step235349 : Forces 13 101 12 [2,1,0,8,0,9,10,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step331103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331104⟩, True.intro⟩, step331105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154038 : Forces 13 101 11 [2,1,0,8,0,9,10,4,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step235349
  decide +kernel

theorem step154039 : Forces 13 101 11 [2,1,0,8,0,9,0,4,10,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step90861 : Forces 13 101 10 [2,1,0,8,0,9,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step154035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154036⟩, True.intro⟩, step154037⟩, True.intro⟩, step154038⟩, True.intro⟩, step154039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90862 : Forces 13 101 10 [2,1,0,8,0,0,9,4,0,7,6,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step90863 : Forces 13 101 10 [2,1,0,8,0,0,0,4,9,7,6,5] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step43753 : Forces 13 101 9 [2,1,0,8,0,0,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step90858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90859⟩, True.intro⟩, step90860⟩, step90861⟩, step90862⟩, True.intro⟩, step90863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90864 : Forces 13 101 10 [2,1,0,0,8,0,0,4,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step90865 : Forces 13 101 10 [2,1,9,0,8,0,0,4,0,7,6,5] [] Required := by
  refine priced 10000 [(1667,p 0x2a4a5044d18c5162106),(1666,p 0x99294113463142908),(1667,p 0x1294913463142108)] ?_
  decide +kernel

theorem step90866 : Forces 13 101 10 [2,1,0,9,8,0,0,4,0,7,6,5] [] Required := by
  refine priced 10002 [(175,p 0xc9894154c8314418834618830c2),(351,p 0xc9894154c831441882c518828c2),(527,p 0xc96941344831439882c518828c2)] ?_
  decide +kernel

theorem step154040 : Forces 13 101 11 [2,1,0,0,8,9,0,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step154041 : Forces 13 101 11 [2,1,10,0,8,9,0,4,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154042 : Forces 13 101 11 [2,1,0,10,8,9,0,4,0,7,6,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step154043 : Forces 13 101 11 [2,1,0,0,8,9,10,4,0,7,6,5] [] Required := by
  refine priced 10003 [(667,p 0x32625029271293112c518828c2),(1333,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step154044 : Forces 13 101 11 [2,1,0,0,8,9,0,4,10,7,6,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step90867 : Forces 13 101 10 [2,1,0,0,8,9,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step154040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154041⟩, step154042⟩, True.intro⟩, True.intro⟩, step154043⟩, True.intro⟩, step154044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90868 : Forces 13 101 10 [2,1,0,0,8,0,9,4,0,7,6,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step90869 : Forces 13 101 10 [2,1,0,0,8,0,0,4,9,7,6,5] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step43754 : Forces 13 101 9 [2,1,0,0,8,0,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step90864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90865⟩, step90866⟩, True.intro⟩, step90867⟩, step90868⟩, True.intro⟩, step90869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90870 : Forces 13 101 10 [2,1,0,0,0,8,0,4,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step90871 : Forces 13 101 10 [2,1,9,0,0,8,0,4,0,7,6,5] [] Required := by
  refine priced 5 [(1,p 0x54a4a0890730d2c420c2104),(1,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step154045 : Forces 13 101 11 [2,1,0,9,0,8,0,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154046 : Forces 13 101 11 [2,1,10,9,0,8,0,4,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154047 : Forces 13 101 11 [2,1,0,9,10,8,0,4,0,7,6,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step154048 : Forces 13 101 11 [2,1,0,9,0,8,10,4,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step154049 : Forces 13 101 11 [2,1,0,9,0,8,0,4,10,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step90872 : Forces 13 101 10 [2,1,0,9,0,8,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step154045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154046⟩, True.intro⟩, step154047⟩, True.intro⟩, step154048⟩, True.intro⟩, step154049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154050 : Forces 13 101 11 [2,1,0,0,9,8,0,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step154051 : Forces 13 101 11 [2,1,10,0,9,8,0,4,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step331107 : Forces 13 101 13 [2,1,0,10,9,8,0,4,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step331108 : Forces 13 101 13 [2,1,12,10,9,8,0,4,0,7,6,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step428816 : Forces 13 101 15 [2,1,0,10,9,8,12,4,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428817 : Forces 13 101 15 [2,1,14,10,9,8,12,4,0,7,6,5] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step428818 : Forces 13 101 15 [2,1,0,10,9,8,12,4,14,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step395355 : Forces 13 101 14 [2,1,0,10,9,8,12,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step428816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331109 : Forces 13 101 13 [2,1,0,10,9,8,12,4,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step395355
  decide +kernel

theorem step331110 : Forces 13 101 13 [2,1,0,10,9,8,0,4,12,7,6,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step235350 : Forces 13 101 12 [2,1,0,10,9,8,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step331107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331109⟩, True.intro⟩, step331110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154052 : Forces 13 101 11 [2,1,0,10,9,8,0,4,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step235350
  decide +kernel

theorem step154053 : Forces 13 101 11 [2,1,0,0,9,8,10,4,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step154054 : Forces 13 101 11 [2,1,0,0,9,8,0,4,10,7,6,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step90873 : Forces 13 101 10 [2,1,0,0,9,8,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step154050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154051⟩, step154052⟩, True.intro⟩, True.intro⟩, step154053⟩, True.intro⟩, step154054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90874 : Forces 13 101 10 [2,1,0,0,0,8,9,4,0,7,6,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step90875 : Forces 13 101 10 [2,1,0,0,0,8,0,4,9,7,6,5] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step43755 : Forces 13 101 9 [2,1,0,0,0,8,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step90870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90871⟩, step90872⟩, step90873⟩, True.intro⟩, step90874⟩, True.intro⟩, step90875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90876 : Forces 13 101 10 [2,1,0,0,0,0,8,4,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step90877 : Forces 13 101 10 [2,1,9,0,0,0,8,4,0,7,6,5] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step154055 : Forces 13 101 11 [2,1,0,9,0,0,8,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step154056 : Forces 13 101 11 [2,1,10,9,0,0,8,4,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154057 : Forces 13 101 11 [2,1,0,9,10,0,8,4,0,7,6,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step154058 : Forces 13 101 11 [2,1,0,9,0,10,8,4,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step154059 : Forces 13 101 11 [2,1,0,9,0,0,8,4,10,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step90878 : Forces 13 101 10 [2,1,0,9,0,0,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step154055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154056⟩, True.intro⟩, step154057⟩, step154058⟩, True.intro⟩, True.intro⟩, step154059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154060 : Forces 13 101 11 [2,1,0,0,9,0,8,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step154061 : Forces 13 101 11 [2,1,10,0,9,0,8,4,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154062 : Forces 13 101 11 [2,1,0,10,9,0,8,4,0,7,6,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831431882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step154063 : Forces 13 101 11 [2,1,0,0,9,10,8,4,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step154064 : Forces 13 101 11 [2,1,0,0,9,0,8,4,10,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step90879 : Forces 13 101 10 [2,1,0,0,9,0,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step154060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154061⟩, step154062⟩, True.intro⟩, step154063⟩, True.intro⟩, True.intro⟩, step154064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154065 : Forces 13 101 11 [2,1,0,0,0,9,8,4,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step154066 : Forces 13 101 11 [2,1,10,0,0,9,8,4,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step428819 : Forces 13 101 15 [2,1,0,10,0,9,8,4,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step428820 : Forces 13 101 15 [2,1,14,10,0,9,8,4,0,7,6,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step443111 : Forces 13 101 16 [2,1,0,10,14,9,8,4,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443112 : Forces 13 101 16 [2,1,15,10,14,9,8,4,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step443113 : Forces 13 101 16 [2,1,0,10,14,9,8,4,15,7,6,5] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step428821 : Forces 13 101 15 [2,1,0,10,14,9,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step443111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428822 : Forces 13 101 15 [2,1,0,10,0,9,8,4,14,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step395356 : Forces 13 101 14 [2,1,0,10,0,9,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step428819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428820⟩, True.intro⟩, step428821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331111 : Forces 13 101 13 [2,1,0,10,0,9,8,4,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step395356
  decide +kernel

theorem step235351 : Forces 13 101 12 [2,1,0,10,0,9,8,4,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step331111
  decide +kernel

theorem step154067 : Forces 13 101 11 [2,1,0,10,0,9,8,4,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step235351
  decide +kernel

theorem step154068 : Forces 13 101 11 [2,1,0,0,10,9,8,4,0,7,6,5] [] Required := by
  refine priced 10003 [(667,p 0x32625029271293112c518828c2),(1333,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step154069 : Forces 13 101 11 [2,1,0,0,0,9,8,4,10,7,6,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step90880 : Forces 13 101 10 [2,1,0,0,0,9,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step154065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154066⟩, step154067⟩, step154068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90881 : Forces 13 101 10 [2,1,0,0,0,0,8,4,9,7,6,5] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step43756 : Forces 13 101 9 [2,1,0,0,0,0,8,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step90876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90877⟩, step90878⟩, step90879⟩, step90880⟩, True.intro⟩, True.intro⟩, step90881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43757 : Forces 13 101 9 [2,1,0,0,0,0,0,4,8,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step19543 : Forces 13 101 8 [2,1,0,0,0,0,0,4,0,7,6,5] [] Required := by
  refine splitGap ?_ step43751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43752⟩, step43753⟩, step43754⟩, step43755⟩, step43756⟩, True.intro⟩, step43757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3366 : Forces 13 101 6 [2,1,0,0,0,0,0,0,4,0,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb2c98a4994d344f2c518828c2),(1,p 0xcb2c98a4934d13cd24418820c2),(1,p 0x32c98a51344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step3367 : Forces 13 101 6 [2,1,5,0,0,0,0,0,4,0,0,0] [] Required := by
  refine priced 10002 [(204,p 0x65964c524ca69a668c41852082102),(204,p 0x65964c524ba69a668c41852082102),(204,p 0x65964c524ba699e68a41852082102),(102,p 0x65964c5249a699e58a41852082102),(102,p 0x65964c5249a689e58a41852082102),(102,p 0x65964c5249a689e58a41842082102),(306,p 0x65964c5249a679e58a41842082102),(205,p 0x32cb262924d33cf2c420c2104),(204,p 0x19316b2679e314a),(204,p 0x64b5ac318c),(3469,p 0x6318)] ?_
  decide +kernel

theorem step3368 : Forces 13 101 6 [2,1,0,5,0,0,0,0,4,0,0,0] [] Required := by
  refine priced 10000 [(667,p 0x65964c524ca69a239482c518828c2),(666,p 0x65964c5249a689e314824418820c2),(4000,p 0x6318)] ?_
  decide +kernel

theorem step3369 : Forces 13 101 6 [2,1,0,0,5,0,0,0,4,0,0,0] [] Required := by
  refine priced 10000 [(294,p 0x65964c524caa992628f34518828c2),(294,p 0x65964c524ba6890628f2c518828c2),(294,p 0x65964c524ba6890628d2c518828c2),(589,p 0x65964a5249a278e628b1c318818c2),(1176,p 0x325ad6),(2647,p 0x6318)] ?_
  decide +kernel

theorem step3370 : Forces 13 101 6 [2,1,0,0,0,5,0,0,4,0,0,0] [] Required := by
  refine priced 10001 [(435,p 0x65964c524caa49cc4cf34618828c2),(217,p 0x65964c524aa649cc3cd2c518820c2),(218,p 0x65964c524aa649cc3cd24418820c2),(434,p 0x65964c5249a639cc3cb24418818c2),(1305,p 0x325ad6),(2174,p 0x6318)] ?_
  decide +kernel

theorem step3371 : Forces 13 101 6 [2,1,0,0,0,0,5,0,4,0,0,0] [] Required := by
  refine priced 10001 [(435,p 0x65964c524c9483934cf34618828c2),(217,p 0x65964c524a9283933cd2c518820c2),(218,p 0x65964c524a9283933cd24418820c2),(434,p 0x65964c524992838f3cb24418818c2),(1305,p 0x325ad6),(2174,p 0x6318)] ?_
  decide +kernel

theorem step3372 : Forces 13 101 6 [2,1,0,0,0,0,0,5,4,0,0,0] [] Required := by
  refine priced 10001 [(435,p 0x65964c52462905534cf34618828c2),(217,p 0x65964c52452904d33cd2c518820c2),(218,p 0x65964c52452904d33cd24418820c2),(434,p 0x32cb262924cf3cb24418818c2),(1305,p 0x325ad6),(2174,p 0x6318)] ?_
  decide +kernel

theorem step3373 : Forces 13 101 6 [2,1,0,0,0,0,0,0,4,5,0,0] [] Required := by
  refine priced 18 [(1,p 0x659316a18b4994d344f2c518828c2),(1,p 0x659316a18b4934d13cd24418820c2),(1,p 0x32c98b51344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step3374 : Forces 13 101 6 [2,1,0,0,0,0,0,0,4,0,5,0] [] Required := by
  refine priced 10002 [(417,p 0x64c62cc98a4995d34cf34618830c2),(416,p 0x64c62cc98a4954d33cd2c418820c2),(209,p 0x64c62cc98a4934cf3cb24418820c2),(208,p 0x64c62cc98a4934cf3cb24318818c2)] ?_
  decide +kernel

theorem step8894 : Forces 13 101 7 [2,1,0,0,0,0,0,0,4,0,0,5] [6] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f2c518828c2),(1,p 0x32c98a4934d13cd24418820c2),(1,p 0xc98a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step8895 : Forces 13 101 7 [2,1,6,0,0,0,0,0,4,0,0,5] [] Required := by
  refine priced 10003 [(427,p 0x1964c524caa9a268a41852082902),(61,p 0x1964c524caa99e68a41852082902),(427,p 0x1964c524aa699e68a41852082902),(61,p 0x1964c524aa689e68841842082102),(122,p 0x1964c5249a689e68841842082102),(61,p 0x1964c5249a689e58841842082102),(61,p 0x1964b5249a689e58841842082102),(60,p 0x1964b52499e79a2108),(732,p 0xc5ac79a294a)] ?_
  decide +kernel

theorem step8896 : Forces 13 101 7 [2,1,0,6,0,0,0,0,4,0,0,5] [] Required := by
  refine priced 10000 [(667,p 0x1964c524ca69a239482c518828c2),(666,p 0x1964c5249a689e314824418820c2)] ?_
  decide +kernel

theorem step19544 : Forces 13 101 8 [2,1,0,0,6,0,0,0,4,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19545 : Forces 13 101 8 [2,1,7,0,6,0,0,0,4,0,0,5] [] Required := by
  refine priced 10001 [(435,p 0xcb262926554c931478c41862082902),(217,p 0xcb262925534c731468a41852082102),(218,p 0xcb262925534c731468841842082102),(434,p 0x65931492699e398a2c420c2104),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step19546 : Forces 13 101 8 [2,1,0,7,6,0,0,0,4,0,0,5] [] Required := by
  refine priced 10003 [(256,p 0xcb262926554c9314398834518828c2),(513,p 0xcb262926554c8314398834518828c2),(257,p 0xcb262925533c731439882c518828c2),(512,p 0x19294a1e318c)] ?_
  decide +kernel

theorem step19547 : Forces 13 101 8 [2,1,0,0,6,7,0,0,4,0,0,5] [] Required := by
  refine priced 10003 [(351,p 0xcb2629265728e612728f34618830c2),(351,p 0xcb2629265524e612728f34618830c2),(351,p 0xcb25a924cf1ce60e728b1c318818c2),(175,p 0x65729492278e73091c318818c2)] ?_
  decide +kernel

theorem step19548 : Forces 13 101 8 [2,1,0,0,6,0,7,0,4,0,0,5] [] Required := by
  refine priced 10003 [(373,p 0xcb262925ca41c990628f2c518828c2),(523,p 0xcb2629254a41c990628f2c518828c2),(74,p 0xcb262924c941c78e628b24418818c2),(373,p 0xcb25a924c841c78e628b1c318818c2),(150,p 0xc94a508420318c1c318818c2)] ?_
  decide +kernel

theorem step19549 : Forces 13 101 8 [2,1,0,0,6,0,0,7,4,0,0,5] [] Required := by
  refine priced 10003 [(256,p 0xcb2629231482ea92628f2c518828c2),(513,p 0xcb26292314826990628f2c518828c2),(257,p 0xcb26292314826990628d2c518828c2)] ?_
  decide +kernel

theorem step19550 : Forces 13 101 8 [2,1,0,0,6,0,0,0,4,7,0,5] [] Required := by
  refine priced 10002 [(297,p 0xc98b50c5a4caa990628f34618830c2),(248,p 0xc98b50c5a4ca6990628f2c518828c2),(445,p 0xc98b50c5a4aa678e628d24418820c2),(50,p 0xc98b50c5a4aa678e628b1c318818c2),(445,p 0xc98b50c5a4aa278e628b1c318818c2)] ?_
  decide +kernel

theorem step43758 : Forces 13 101 9 [2,1,0,0,6,0,0,0,4,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step43759 : Forces 13 101 9 [2,1,8,0,6,0,0,0,4,0,7,5] [] Required := by
  refine priced 9998 [(256,p 0x3262926554c931478c41862083102),(513,p 0x3262925d34c831468a41852082902),(513,p 0x1931492699e398a2c420c2104),(256,p 0x294a2279a318a)] ?_
  decide +kernel

theorem step43760 : Forces 13 101 9 [2,1,0,8,6,0,0,0,4,0,7,5] [] Required := by
  refine priced 9999 [(952,p 0x3262926534c831439882c518828c2),(159,p 0x3262924d13c731439882c518828c2),(238,p 0xb52879a318a)] ?_
  decide +kernel

theorem step43761 : Forces 13 101 9 [2,1,0,0,6,8,0,0,4,0,7,5] [] Required := by
  refine priced 10003 [(667,p 0x32629265524e612728f34618830c2),(666,p 0x325a924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step90882 : Forces 13 101 10 [2,1,0,0,6,0,8,0,4,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step90883 : Forces 13 101 10 [2,1,9,0,6,0,8,0,4,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step90884 : Forces 13 101 10 [2,1,0,9,6,0,8,0,4,0,7,5] [] Required := by
  refine priced 10000 [(667,p 0x1931492e520e4c831439882c518828c2),(666,p 0x193149264a0e447314318824418820c2)] ?_
  decide +kernel

theorem step90885 : Forces 13 101 10 [2,1,0,0,6,9,8,0,4,0,7,5] [] Required := by
  refine priced 10003 [(667,p 0x19314932520e250612828f34618830c2),(666,p 0x64b524990838b1c318818c2)] ?_
  decide +kernel

theorem step90886 : Forces 13 101 10 [2,1,0,0,6,0,8,9,4,0,7,5] [] Required := by
  refine priced 10002 [(103,p 0x19314918a40c51cb9462913c718838c2),(516,p 0x19314918a40b51c992628f2c518828c2),(309,p 0xc98a48c520990628f2c518828c2)] ?_
  decide +kernel

theorem step90887 : Forces 13 101 10 [2,1,0,0,6,0,8,0,4,9,7,5] [] Required := by
  refine priced 10001 [(417,p 0x5ca41c990628f2c518828c2),(416,p 0x5ca41c88e628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step43762 : Forces 13 101 9 [2,1,0,0,6,0,8,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step90882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90883⟩, step90884⟩, True.intro⟩, step90885⟩, True.intro⟩, step90886⟩, True.intro⟩, step90887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43763 : Forces 13 101 9 [2,1,0,0,6,0,0,8,4,0,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step43764 : Forces 13 101 9 [2,1,0,0,6,0,0,0,4,8,7,5] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step19551 : Forces 13 101 8 [2,1,0,0,6,0,0,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step43758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43759⟩, step43760⟩, True.intro⟩, step43761⟩, step43762⟩, step43763⟩, True.intro⟩, step43764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8897 : Forces 13 101 7 [2,1,0,0,6,0,0,0,4,0,0,5] [] Required := by
  refine splitGap ?_ step19544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19545⟩, step19546⟩, True.intro⟩, step19547⟩, step19548⟩, step19549⟩, True.intro⟩, step19550⟩, step19551⟩, True.intro⟩
  decide +kernel

theorem step8898 : Forces 13 101 7 [2,1,0,0,0,6,0,0,4,0,0,5] [] Required := by
  refine priced 9997 [(222,p 0x1964c524cae51cc4cf34618830c2),(222,p 0x1964c524caa51cc4cf34618830c2),(223,p 0x1964c524aa641cc3cd24418820c2),(444,p 0x1964c5249a641cc3cd24418820c2),(222,p 0x195ca52499e39cc3491c318818c2)] ?_
  decide +kernel

end Pure13L101
