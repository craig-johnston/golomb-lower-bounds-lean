import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20435 : Forces 13 101 8 [3,1,0,0,0,0,0,5,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c52462904d344f2c518828c2),(1,p 0xcb262924d13cd24418820c2),(1,p 0x32629444f34b1c318818c2)] ?_
  decide +kernel

theorem step20436 : Forces 13 101 8 [3,1,7,0,0,0,0,5,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step46807 : Forces 13 101 9 [3,1,0,7,0,0,0,5,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step46808 : Forces 13 101 9 [3,1,8,7,0,0,0,5,6,0,0,2] [] Required := by
  refine priced 10001 [(411,p 0x659314918a4154d118a40c51852882942),(222,p 0x659314918a4134d118a40c51852882942),(126,p 0x659314916a41345118a40a51852882942),(159,p 0x6592d4914a41345114a40a51852882942),(601,p 0x64c5288a2314a),(32,p 0x64c52889a294a),(31,p 0x64a52889a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step46809 : Forces 13 101 9 [3,1,0,7,8,0,0,5,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step46810 : Forces 13 101 9 [3,1,0,7,0,8,0,5,6,0,0,2] [] Required := by
  refine priced 10000 [(133,p 0x659314918a41524e622394834618830c2),(667,p 0x659314918a41524e62239482c518828c2),(400,p 0x659294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step46811 : Forces 13 101 9 [3,1,0,7,0,0,8,5,6,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step46812 : Forces 13 101 9 [3,1,0,7,0,0,0,5,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step96042 : Forces 13 101 10 [3,1,0,7,0,0,0,5,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step96043 : Forces 13 101 10 [3,1,9,7,0,0,0,5,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step96044 : Forces 13 101 10 [3,1,0,7,9,0,0,5,6,0,8,2] [] Required := by
  refine priced 10001 [(571,p 0x19314918a4134c831439882c518828c2),(286,p 0x19314918a4134c731431882c518828c2),(286,p 0x19314916a4134c731431882c518820c2),(857,p 0x1e318c)] ?_
  decide +kernel

theorem step341382 : Forces 13 101 13 [3,1,0,7,0,9,0,5,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step341383 : Forces 13 101 13 [3,1,12,7,0,9,0,5,6,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730f18a40a51852882942),(2,p 0x39ce)] ?_
  decide +kernel

theorem step341384 : Forces 13 101 13 [3,1,0,7,12,9,0,5,6,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step399953 : Forces 13 101 14 [3,1,0,7,0,9,12,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399954 : Forces 13 101 14 [3,1,13,7,0,9,12,5,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step399955 : Forces 13 101 14 [3,1,0,7,13,9,12,5,6,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step399956 : Forces 13 101 14 [3,1,0,7,0,9,12,5,6,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step341385 : Forces 13 101 13 [3,1,0,7,0,9,12,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step399953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399954⟩, True.intro⟩, step399955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341386 : Forces 13 101 13 [3,1,0,7,0,9,0,5,6,12,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step245337 : Forces 13 101 12 [3,1,0,7,0,9,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step341382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341383⟩, True.intro⟩, step341384⟩, True.intro⟩, step341385⟩, True.intro⟩, True.intro⟩, step341386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160726 : Forces 13 101 11 [3,1,0,7,0,9,0,5,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step245337
  decide +kernel

theorem step96045 : Forces 13 101 10 [3,1,0,7,0,9,0,5,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160726
  decide +kernel

theorem step96046 : Forces 13 101 10 [3,1,0,7,0,0,9,5,6,0,8,2] [] Required := by
  refine priced 99 [(8,p 0x19314918a40a51c9a239482c518828c2),(1,p 0xc98a48a5209a239482c518828c2),(3,p 0x64a52489a294824418820c2),(6,p 0x318c)] ?_
  decide +kernel

theorem step96047 : Forces 13 101 10 [3,1,0,7,0,0,0,5,6,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step46813 : Forces 13 101 9 [3,1,0,7,0,0,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step96042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96043⟩, True.intro⟩, step96044⟩, step96045⟩, step96046⟩, True.intro⟩, True.intro⟩, step96047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20437 : Forces 13 101 8 [3,1,0,7,0,0,0,5,6,0,0,2] [] Required := by
  refine splitGap ?_ step46807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46808⟩, True.intro⟩, step46809⟩, step46810⟩, step46811⟩, True.intro⟩, True.intro⟩, step46812⟩, step46813⟩, True.intro⟩
  decide +kernel

theorem step20438 : Forces 13 101 8 [3,1,0,0,7,0,0,5,6,0,0,2] [] Required := by
  refine priced 10000 [(270,p 0xcb2629231482a992628f34618830c2),(451,p 0xcb2629231482a992628d2c518828c2),(270,p 0xcb2629231482a990628d2c518828c2),(90,p 0x64a52879a318a1c318818c2),(90,p 0xb5ac318c)] ?_
  decide +kernel

theorem step46814 : Forces 13 101 9 [3,1,0,0,0,7,0,5,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46815 : Forces 13 101 9 [3,1,8,0,0,7,0,5,6,0,0,2] [] Required := by
  refine priced 10003 [(492,p 0x659314918a41528e62668c41862083102),(164,p 0x659314916a41324e61e68841842082102),(82,p 0x659314914a41324e61e58841842082102),(82,p 0x659294914a41324e61e58841842082102),(82,p 0x659294914a41320e61a58841842082102),(1885,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step46816 : Forces 13 101 9 [3,1,0,8,0,7,0,5,6,0,0,2] [] Required := by
  refine priced 10000 [(133,p 0x659314918a41524e622394834618830c2),(667,p 0x659314918a41524e62239482c518828c2),(400,p 0x659294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step46817 : Forces 13 101 9 [3,1,0,0,8,7,0,5,6,0,0,2] [] Required := by
  refine priced 25 [(2,p 0x659314918a41528e612728f34618828c2),(1,p 0x65729490e73891c318818c2)] ?_
  decide +kernel

theorem step46818 : Forces 13 101 9 [3,1,0,0,0,7,8,5,6,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x659314918a40c51c628c4d344818838c2),(302,p 0x659314918a40a51c528c4cf2c518820c2),(755,p 0xcb262923cd24418820c2),(333,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step46819 : Forces 13 101 9 [3,1,0,0,0,7,0,5,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96048 : Forces 13 101 10 [3,1,0,0,0,7,0,5,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96049 : Forces 13 101 10 [3,1,9,0,0,7,0,5,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step341387 : Forces 13 101 13 [3,1,0,9,0,7,0,5,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step430587 : Forces 13 101 15 [3,1,12,9,0,7,0,5,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step430588 : Forces 13 101 15 [3,1,12,9,14,7,0,5,6,0,8,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step430589 : Forces 13 101 15 [3,1,12,9,0,7,14,5,6,0,8,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step430590 : Forces 13 101 15 [3,1,12,9,0,7,0,5,6,14,8,2] [] Required := by
  refine collision 1 4 9 11 22 ?_
  decide +kernel

theorem step399957 : Forces 13 101 14 [3,1,12,9,0,7,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step430587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430588⟩, True.intro⟩, step430589⟩, True.intro⟩, True.intro⟩, step430590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341388 : Forces 13 101 13 [3,1,12,9,0,7,0,5,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step399957
  decide +kernel

theorem step341389 : Forces 13 101 13 [3,1,0,9,12,7,0,5,6,0,8,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834618828c2),(527,p 0x64c52462904c939841ca2c518820c2)] ?_
  decide +kernel

theorem step399958 : Forces 13 101 14 [3,1,0,9,0,7,12,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399959 : Forces 13 101 14 [3,1,13,9,0,7,12,5,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step399960 : Forces 13 101 14 [3,1,0,9,13,7,12,5,6,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2)] ?_
  decide +kernel

theorem step399961 : Forces 13 101 14 [3,1,0,9,0,7,12,5,6,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step341390 : Forces 13 101 13 [3,1,0,9,0,7,12,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step399958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399959⟩, True.intro⟩, step399960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341391 : Forces 13 101 13 [3,1,0,9,0,7,0,5,6,12,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step245338 : Forces 13 101 12 [3,1,0,9,0,7,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step341387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341388⟩, True.intro⟩, step341389⟩, True.intro⟩, step341390⟩, True.intro⟩, True.intro⟩, step341391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160727 : Forces 13 101 11 [3,1,0,9,0,7,0,5,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step245338
  decide +kernel

theorem step96050 : Forces 13 101 10 [3,1,0,9,0,7,0,5,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160727
  decide +kernel

theorem step96051 : Forces 13 101 10 [3,1,0,0,9,7,0,5,6,0,8,2] [] Required := by
  refine priced 10000 [(333,p 0x19314918a41524e612728d34618830c2),(667,p 0x19314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step96052 : Forces 13 101 10 [3,1,0,0,0,7,9,5,6,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step96053 : Forces 13 101 10 [3,1,0,0,0,7,0,5,6,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46820 : Forces 13 101 9 [3,1,0,0,0,7,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step96048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96049⟩, step96050⟩, step96051⟩, True.intro⟩, step96052⟩, True.intro⟩, True.intro⟩, step96053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20439 : Forces 13 101 8 [3,1,0,0,0,7,0,5,6,0,0,2] [] Required := by
  refine splitGap ?_ step46814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46815⟩, step46816⟩, step46817⟩, True.intro⟩, step46818⟩, True.intro⟩, True.intro⟩, step46819⟩, step46820⟩, True.intro⟩
  decide +kernel

theorem step20440 : Forces 13 101 8 [3,1,0,0,0,0,7,5,6,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0xcb26292314816a3934d12c518828c2),(277,p 0xcb26292314816a39344d2c518828c2),(834,p 0xc94a50f2c91c318818c2),(555,p 0xb5ac2108)] ?_
  decide +kernel

theorem step20441 : Forces 13 101 8 [3,1,0,0,0,0,0,5,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step46821 : Forces 13 101 9 [3,1,0,0,0,0,0,5,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step46822 : Forces 13 101 9 [3,1,8,0,0,0,0,5,6,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step160728 : Forces 13 101 11 [3,1,0,8,0,0,0,5,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step160729 : Forces 13 101 11 [3,1,10,8,0,0,0,5,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step160730 : Forces 13 101 11 [3,1,0,8,10,0,0,5,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step341392 : Forces 13 101 13 [3,1,0,8,0,10,0,5,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step341393 : Forces 13 101 13 [3,1,12,8,0,10,0,5,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730f18a40a51852882942),(2,p 0x39ce)] ?_
  decide +kernel

theorem step341394 : Forces 13 101 13 [3,1,0,8,12,10,0,5,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step399962 : Forces 13 101 14 [3,1,0,8,0,10,12,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399963 : Forces 13 101 14 [3,1,13,8,0,10,12,5,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step399964 : Forces 13 101 14 [3,1,0,8,13,10,12,5,6,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step399965 : Forces 13 101 14 [3,1,0,8,0,10,12,5,6,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step341395 : Forces 13 101 13 [3,1,0,8,0,10,12,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step399962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399963⟩, True.intro⟩, step399964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341396 : Forces 13 101 13 [3,1,0,8,0,10,0,5,6,12,7,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step245339 : Forces 13 101 12 [3,1,0,8,0,10,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step341392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341393⟩, True.intro⟩, step341394⟩, True.intro⟩, step341395⟩, True.intro⟩, True.intro⟩, step341396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160731 : Forces 13 101 11 [3,1,0,8,0,10,0,5,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step245339
  decide +kernel

theorem step160732 : Forces 13 101 11 [3,1,0,8,0,0,10,5,6,0,7,2] [] Required := by
  refine priced 40 [(3,p 0x19314918a40a51c9a239482c518828c2),(1,p 0x19314918a40a51c99e31482c518828c2),(2,p 0xd14a50e18c4),(4,p 0x318c)] ?_
  decide +kernel

theorem step160733 : Forces 13 101 11 [3,1,0,8,0,0,0,5,6,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step96054 : Forces 13 101 10 [3,1,0,8,0,0,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step160728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160729⟩, True.intro⟩, step160730⟩, step160731⟩, step160732⟩, True.intro⟩, True.intro⟩, step160733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46823 : Forces 13 101 9 [3,1,0,8,0,0,0,5,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96054
  decide +kernel

theorem step46824 : Forces 13 101 9 [3,1,0,0,8,0,0,5,6,0,7,2] [] Required := by
  refine priced 10002 [(253,p 0x32629231482a992628f34618828c2),(506,p 0x32629231482a992628d2c518828c2),(254,p 0x326292314826990628d2c518828c2),(126,p 0x294a1e68c62891c318818c2),(127,p 0x318c)] ?_
  decide +kernel

theorem step160734 : Forces 13 101 11 [3,1,0,0,0,8,0,5,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step160735 : Forces 13 101 11 [3,1,10,0,0,8,0,5,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step341397 : Forces 13 101 13 [3,1,0,10,0,8,0,5,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step341398 : Forces 13 101 13 [3,1,12,10,0,8,0,5,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939878c520528c2944),(2,p 0x739c294a)] ?_
  decide +kernel

theorem step399966 : Forces 13 101 14 [3,1,0,10,12,8,0,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step399967 : Forces 13 101 14 [3,1,13,10,12,8,0,5,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step430591 : Forces 13 101 15 [3,1,0,10,12,8,13,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430592 : Forces 13 101 15 [3,1,14,10,12,8,13,5,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step430593 : Forces 13 101 15 [3,1,0,10,12,8,13,5,6,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step399968 : Forces 13 101 14 [3,1,0,10,12,8,13,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step430591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399969 : Forces 13 101 14 [3,1,0,10,12,8,0,5,6,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step341399 : Forces 13 101 13 [3,1,0,10,12,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step399966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399968⟩, True.intro⟩, True.intro⟩, step399969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399970 : Forces 13 101 14 [3,1,0,10,0,8,12,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399971 : Forces 13 101 14 [3,1,13,10,0,8,12,5,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step399972 : Forces 13 101 14 [3,1,0,10,13,8,12,5,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step399973 : Forces 13 101 14 [3,1,0,10,0,8,12,5,6,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step341400 : Forces 13 101 13 [3,1,0,10,0,8,12,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step399970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399971⟩, True.intro⟩, step399972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341401 : Forces 13 101 13 [3,1,0,10,0,8,0,5,6,12,7,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step245340 : Forces 13 101 12 [3,1,0,10,0,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step341397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341398⟩, True.intro⟩, step341399⟩, True.intro⟩, step341400⟩, True.intro⟩, True.intro⟩, step341401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160736 : Forces 13 101 11 [3,1,0,10,0,8,0,5,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step245340
  decide +kernel

theorem step341402 : Forces 13 101 13 [3,1,0,0,10,8,0,5,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step430594 : Forces 13 101 15 [3,1,12,0,10,8,0,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step430595 : Forces 13 101 15 [3,1,12,14,10,8,0,5,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step443782 : Forces 13 101 16 [3,1,12,0,10,8,14,5,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443783 : Forces 13 101 16 [3,1,12,15,10,8,14,5,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step443784 : Forces 13 101 16 [3,1,12,0,10,8,14,5,6,15,7,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step430596 : Forces 13 101 15 [3,1,12,0,10,8,14,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step443782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430597 : Forces 13 101 15 [3,1,12,0,10,8,0,5,6,14,7,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468a41852082102)] ?_
  decide +kernel

theorem step399974 : Forces 13 101 14 [3,1,12,0,10,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step430594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430595⟩, True.intro⟩, True.intro⟩, step430596⟩, True.intro⟩, True.intro⟩, step430597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341403 : Forces 13 101 13 [3,1,12,0,10,8,0,5,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step399974
  decide +kernel

theorem step399975 : Forces 13 101 14 [3,1,0,12,10,8,0,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step399976 : Forces 13 101 14 [3,1,13,12,10,8,0,5,6,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step399977 : Forces 13 101 14 [3,1,0,12,10,8,13,5,6,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step399978 : Forces 13 101 14 [3,1,0,12,10,8,0,5,6,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step341404 : Forces 13 101 13 [3,1,0,12,10,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step399975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399977⟩, True.intro⟩, True.intro⟩, step399978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341405 : Forces 13 101 13 [3,1,0,0,10,8,12,5,6,0,7,2] [] Required := by
  refine priced 40 [(1,p 0x326292314814a38f34618828c2),(3,p 0x326292314814a38d2c518828c2),(1,p 0x48e18c4)] ?_
  decide +kernel

theorem step341406 : Forces 13 101 13 [3,1,0,0,10,8,0,5,6,12,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step245341 : Forces 13 101 12 [3,1,0,0,10,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step341402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341403⟩, step341404⟩, True.intro⟩, True.intro⟩, step341405⟩, True.intro⟩, True.intro⟩, step341406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160737 : Forces 13 101 11 [3,1,0,0,10,8,0,5,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step245341
  decide +kernel

theorem step160738 : Forces 13 101 11 [3,1,0,0,0,8,10,5,6,0,7,2] [] Required := by
  refine priced 50 [(2,p 0xc98a48c520528e4cf2c518828c2),(3,p 0xc98a48c520528e44d2c518820c2),(4,p 0x1648e18c4),(2,p 0x2108)] ?_
  decide +kernel

theorem step160739 : Forces 13 101 11 [3,1,0,0,0,8,0,5,6,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96055 : Forces 13 101 10 [3,1,0,0,0,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step160734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160735⟩, step160736⟩, step160737⟩, True.intro⟩, step160738⟩, True.intro⟩, True.intro⟩, step160739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46825 : Forces 13 101 9 [3,1,0,0,0,8,0,5,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96055
  decide +kernel

theorem step46826 : Forces 13 101 9 [3,1,0,0,0,0,8,5,6,0,7,2] [] Required := by
  refine priced 99 [(1,p 0x326292314818a3954d12c518828c2),(8,p 0x326292314814a39344f2c518828c2),(6,p 0x14a50f2c91c318818c2),(1,p 0x7962108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step46827 : Forces 13 101 9 [3,1,0,0,0,0,0,5,6,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step20442 : Forces 13 101 8 [3,1,0,0,0,0,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step46821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46822⟩, step46823⟩, step46824⟩, step46825⟩, step46826⟩, True.intro⟩, True.intro⟩, step46827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9190 : Forces 13 101 7 [3,1,0,0,0,0,0,5,6,0,0,2] [] Required := by
  refine splitGap ?_ step20435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20436⟩, step20437⟩, step20438⟩, step20439⟩, step20440⟩, True.intro⟩, True.intro⟩, step20441⟩, step20442⟩, True.intro⟩
  decide +kernel

theorem step20443 : Forces 13 101 8 [3,1,0,0,0,0,0,5,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step20444 : Forces 13 101 8 [3,1,7,0,0,0,0,5,0,6,0,2] [] Required := by
  refine priced 80 [(1,p 0xc98b51931282a9a268c41862082902),(1,p 0xc98b51931282a8a268a41852082902),(11,p 0xc98b51529282289a58841842082102),(5,p 0xc98b51525282269a2108),(9,p 0x79a294a),(8,p 0x294a)] ?_
  decide +kernel

end Pure13L101
